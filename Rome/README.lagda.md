# Rome: A walk-through

```agda 
module Rome.README where 
```

## Installation
[Install Agda](https://agda.readthedocs.io/en/nightly/getting-started/installation.html) and Agda's [standard library](https://github.com/agda/agda-stdlib). This repository was built on:
- [agda 2.8.0.2](https://github.com/agda/agda/releases/#release-v2.8.0.2) (branch [release-2.8.0.2](https://github.com/agda/agda/tree/release-2.8.0.2))
- [agda-stdlib 2.4](https://github.com/agda/agda-stdlib/releases/tag/v2.4) (branch [v2.4-release](https://github.com/agda/agda-stdlib/tree/v2.4-release))

You can install specific agda versions either by:
1. downloading binaries from tagged [agda](https://github.com/agda/agda/tags) and [agda-stdlib](https://github.com/agda/agda-stdlib/tags) releases; or, 
2. installing a specific branch (e.g., `release-2.8.0.2`) via [Agda's source](https://github.com/agda/agda) and likewise cloning and checking out a specific branch of [agda-stdlib](https://github.com/agda/agda-stdlib). 

Rome should compile on slightly older/newer versions. At the time of writing, Agda 2.9 and 2.10 have been released, but do not have a compatible standard library release.

# Technical Overview

This document serves to guide the reader through the Rome development. You may quickly verify every file in this development compiles by importing (or compiling separately) the following module:

```agda
open import Rome.All public
```

N.b., as to the "safeness" of this development, that `--safe` is a flag in the parent directory's [agda-lib](../Rome.agda-lib), and `--safe` is specified as a flag in each file's OPTIONS pragma.

## Prelude 

Firstly, `Rome.Prelude` re-exports a number of modules from Agda's standard libraries and provides some common utilities. 

```agda 
open import Rome.Prelude.Base public
```

We borrow some notation and conventions from HoTT, e.g. we write: 
- `ap` for *action on paths* in lieu of `cong`;
- `tr` for *transport* in lieu of `subst`; 
- `_⁻¹` for sym; and
- `_○_` for trans

**But**, we do *not* presume univalence in any form, nor is this a cubical Agda development. To facilitate wide reuse of syntax like `_○_` for transitivity and `_⁻¹` for symmetry across propositional equality, homotopy, and type equivalence, we create a typeclass for Groupoid and Order syntax in:

```agda
open import Rome.Prelude.Groupoids public
```

We also add some functionality for homotopies in:

```agda 
open import Rome.Prelude.Homotopies public
``` 

Although these are rarely used used. 

The modules `Levels` and `Sets`

```agda 
open import Rome.Prelude.GVars.Levels public
open import Rome.Prelude.GVars.Sets public
``` 

export generalized variables for levels (e.g., ℓ, ℓ₁ , ...) and sets (e.g., A : Set ℓ, B : Set ℓ, ...). 

### Prelude.Containment 

The `Containment` module contains some definitions and lemmas for list containment. Specifically, it has some definitions that help when working with row literals.

```agda
open import Rome.Prelude.Containment public
``` 

## Kind syntax

The syntax of kinds, kinding environments, and type variables is given by:

```agda 
open import Rome.Kinds.Syntax public 
``` 

We also define some generalized variables, e.g., Δ for kinding envs and κ for Kinds, in: 
```agda 
open import Rome.Kinds.GVars public
```

That syntactic kind equality is decidable is defined in: 

```agda 
open import Rome.Kinds.Properties.Decidability public
```

## Types

The syntax of types, row literals, and predicates is defined in: 

```agda
open import Rome.Kinds.Syntax public
``` 

Type renaming and substitution are defined in: 

```agda 
open import Rome.Types.Renaming public
open import Rome.Types.Substitution public
``` 

Properties of renaming and substitution (i.e., lemmas and theorems) are defined in:

```agda 
open import Rome.Types.Properties.Renaming public
open import Rome.Types.Properties.Substitution public
```

### Type Equivalence

The inductive relation `_≡ₜ_` for type equivalence, predicate equivalence (≡ₚ), and row literal equivalence (≡ᵣ), as well as their metatheoretic properties, are defined in:

```agda 
open import Rome.Types.Equivalence public
open import Rome.Types.Properties.Equivalence public
```

We also define instances for Groupoid Syntax and a module permitting equational reasoning (see e.g. [Metatheory.Completeness](./Metatheory/Completeness.agda)) in Types.Equivalence.

The claim that Π and Σ commute over λ-bindings is given in:

```agda 
open import Rome.Types.Derivable public
```

## Normal Types

The syntax of normal types is defined in: 

```agda
open import Rome.NormalTypes.Syntax public
``` 

Renaming and substitution, as well as their properties, are defined in:

```agda 
open import Rome.NormalTypes.Renaming public
open import Rome.NormalTypes.Substitution public
open import Rome.NormalTypes.Properties.Renaming public
open import Rome.NormalTypes.Properties.Substitution public
``` 

That normal type equality is syntactically decidable is decidable is defined in: 

```agda 
open import Rome.NormalTypes.Properties.Decidability public
``` 

Canonicity of normal forms is given in: 

```agda 
open import Rome.Metatheory.Canonicity public
``` 

## Semantic Domain 

The semantic domains and Normalization by Evaluation (NbE) machinery is all defined in `NbE`.

The syntax and renaming of semantic types are defined in: 

```agda 
open import Rome.NbE.Syntax public
open import Rome.NbE.Renaming public
```

### Normalization by Evaluatio reification, and evaluation are defined in: 

```agda 
open import Rome.NbE.Normalization public
``` 

## Metatheory

most main theorems and lemmas are housed in `Rome.Metatheory`.

### Canonicity of Normal Types

Canonicity of Normal types is defined in `Rome.Metatheory.Canonicity` (above).

### Stability 

Stability is defined and proven in: 

```agda
open import Rome.Metatheory.Stability public 
``` 

### Soundness 

The soundness logical relation is defined in: 

```agda 
open import Rome.Metatheory.Soundness.Relation public
``` 

We require a great deal of commutativity lemmas to prove the fundamental lemma,
which are given in: 

```agda 
open import Rome.Metatheory.Soundness.Commutativity public
``` 

We also require a great deal of congruence lemmas, given in: 

```agda 
open import Rome.Metatheory.Soundness.Congruence public
``` 

Finally, the fundamental lemma and soundness claim are proven in: 

```agda 
open import Rome.Metatheory.Soundness public 
``` 

### Consistency

The consistency logical relation is defined in: 

```agda 
open import Rome.Metatheory.Consistency.Relation public
``` 

The fundamental lemma and consistency are proven in: 

```agda 
open import Rome.Metatheory.Consistency public 
``` 

### Completeness 

Completeness follows from consistency, which is shown in: 

```agda 
open import Rome.Metatheory.Completeness public
``` 

### Normalization 

That the step relation is normalizing is proven, at least in essence, by:

```agda
open import Rome.Metatheory.Normalization public
``` 

We don't show, crucially, that if a type τ is in normal form then τ ↛...
But I tinkered with this and believe it to be possible. The major impediment is that we do not define equivalence (≡ₜ) as the RST closure of a step-relation. So to prove that a given type does not step, we must restrict `_≡ₜ_`, via a recursive predicate, down to just the steps which are not reflexive, symmetric, or transitive. This gets sort of messy quickly, and is future work. 

This fact was pointed out by a reviewer, and in response I have dampened some claims of normalization in the text. However I believe that, provided the refactoring necessary, it would follow fairly easily. I don't have any reason to suspect it isn't true. 

### Decidability of Type Equivalence

Decidability of type equivalence follows from soundness, completeness,
and the decidability of equality on normal forms:

```agda 
open import Rome.Metatheory.Decidability public
``` 

## Terms

Rome terms, renaming, and substitution are defined in:

```agda
open import Rome.Terms.Syntax public
open import Rome.Terms.Renaming public
open import Rome.Terms.Substitution public
```

We also define some helpful generalized variables in:

```agda
open import Rome.Terms.GVars public
```

We define a number of helpful lemmata in [Entailment](./Terms/Entailment.agda) 
concerning, effectively, that evidence in empty contexts have literal types. For example, given (v : Evidence ∅ (ρ₁ ≲ ρ₂)), we may conclude that ρ₁ and ρ₂ are row literals. This is fairly crucial in our proof of progress.

```agda
open import Rome.Terms.Entailment public
```

### Semantics

We define a reduction of evidence and of terms in:

```agda
open import Rome.Semantics.Reduction public
```

### Progress

Progress for evidence, records, and terms is proven in:

```agda
open import Rome.Metatheory.Progress public
```

