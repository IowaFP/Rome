{-# OPTIONS --allow-unsolved-metas #-}
module Rome.Terms.Substitution where

open import Rome.Prelude hiding ([_]) 

open import Rome.Kinds.Syntax
open import Rome.Kinds.GVars


open import Rome.Types.Syntax
open import Rome.Types.Renaming
open import Rome.Types.Substitution
open import Rome.Types.Equivalence 
open import Rome.Types.Properties.Substitution
open import Rome.Types.Properties.Equivalence

open import Rome.NormalTypes.Syntax
-- open import Rome.Rewrites.NormalTypes
open import Rome.NormalTypes.Renaming
open import Rome.NormalTypes.SynAna
open import Rome.NormalTypes.Substitution
open import Rome.NormalTypes.Properties.Renaming
open import Rome.NormalTypes.Properties.Substitution

open import Rome.NbE.Syntax
open import Rome.NbE.Normalization 
open import Rome.NbE.Renaming

open import Rome.Metatheory.Soundness
open import Rome.Metatheory.Consistency
open import Rome.Metatheory.Stability

open import Rome.Terms.Syntax
open import Rome.Terms.Entailment
open import Rome.Terms.GVars
open import Rome.Terms.Renaming

--------------------------------------------------------------------------------
-- Term and entailmEvidence substitutions
                           
TermSubstitution EvidenceSubstitution : 
  {Δ₁ : KEnv} {Δ₂ : KEnv} 
  (Γ₁ : Env Δ₁) → 
  (Γ₂ : Env Δ₂) → 
  SubstitutionₜNF Δ₁ Δ₂ → Set
TermSubstitution Γ₁ Γ₂ σ = 
  {τ : NormalType _ ★} → Var Γ₁ τ → Term Γ₂ (subₜNF σ τ)

EvidenceSubstitution Γ₁ Γ₂ σ = 
  {κ : Kind} {π : Pred (NormalType _ R[ κ ])} → 
  PVar Γ₁ π → Evidence Γ₂ (subPredₜNF σ π)

record Substitution 
  (Γ₁ : Env Δ₁) 
  (Γ₂ : Env Δ₂) 
  (σ : SubstitutionₜNF Δ₁ Δ₂) : Set where 
  constructor _,_ 
  field 
    terms       : TermSubstitution Γ₁ Γ₂ σ 
    entailments : EvidenceSubstitution Γ₁ Γ₂ σ 
open Substitution public 


--------------------------------------------------------------------------------
-- Lifting substitutions over types and predicates
-- N.b. I can make the transport along ↻-weakenₜNF-subₜNF dissappear by adding
-- it as a rewrite rule, but I don't know if I am comfortable with doing so.
-- The lemma states:
--   weakenₜNF (subₜNF σ τ) ≡ subₜNF (liftsₜNF σ) (weakenₜNF τ)
-- and more or less amounts to the question "should a normal form
-- be renaming then substitution, or substitution then renaming?"
-- I suspect we really want a normal form to be
--   subₜ (subₜ σ₁ ∘ ... ∘ σₙ) τ 
-- where renamings are wrapped into the σ's under the identity
--   subₜ σ (renₜ ρ τ) ≡ subₜ (σ ∘ r) τ 
-- However I'm not interested in pursuing some sort of normalization
-- scheme for substitutions...

lifts : ∀ {σ : SubstitutionₜNF Δ₁ Δ₂} → 
            Substitution Γ₁ Γ₂ σ → Substitution (Γ₁ ,, κ) (Γ₂ ,, κ) (liftsₜNF σ)
lifts {σ = σ} (σₜ , σₑ) .terms (K {τ = τ} v) = conv (↻-weakenₜNF-subₜNF σ τ) (weakenTermByKind (σₜ v))
lifts {σ = σ} (σₜ , σₑ) .entailments (K v) = convEnt (↻-weakenPredₜNF-subPredₜNF σ _) (weakenEntByKind (σₑ v))

liftsType : ∀ {σ : SubstitutionₜNF _ _} →
        Substitution Γ₁ Γ₂ σ → {τ : NormalType _ ★} → Substitution (Γ₁ , τ) (Γ₂ , subₜNF σ τ) σ
liftsType (σₜ , σₑ) .terms Z     =  ` Z 
liftsType (σₜ , σₑ) .terms (S x) =  weakenTermByType (σₜ x)
liftsType (σₜ , σₑ) .entailments (T x) = weakenEntByType (σₑ x)

liftsPred : ∀ {σ : SubstitutionₜNF _ _} →
            Substitution Γ₁ Γ₂ σ → {π : Pred (NormalType _ R[ κ ])} → Substitution (Γ₁ ,,, π) (Γ₂ ,,, subPredₜNF σ π) σ
liftsPred (σₜ , σₑ) .terms (P x) = weakenTermByPred (σₜ x)
liftsPred (σₜ , σₑ) .entailments Z = n-var Z 
liftsPred (σₜ , σₑ) .entailments (S v) = weakenEntByPred (σₑ v)

--------------------------------------------------------------------------------
-- Substitution of evidence variables in entailments and Term variables in terms.

{-
The proof 
First, we need to show that
  subₜ (liftsₜ (liftsₜ (⇑ ∘ σ))) (⇑ (η-norm (` Z))) ≡ ⇑ (η-norm (` Z))
which then reduces the goal to
  reify (eval (⇑ (η-norm (` Z))) (lifte (lifte idEnv))
At which point we have the following (poorly named) identity:
  weaken-⇓ : ∀ {κ' : Kind}(τ : Type (Δ₁ ,, κ') κ) → 
                  ⇓ τ ≡ reify (eval τ (lifte idEnv))
And, just as well, we should ahve that
  ⇓ τ ≡ reify (eval τ (lifte (lifte idEnv)))
which will mean:
  reify (eval (⇑ (η-norm (` Z))) (lifte (lifte idEnv))
  ≡ ⇓ (⇑ (η-norm (` Z)))
From there, stability tells us that
  ⇓ (⇑ (η-norm (` Z))) ≡ η-norm (` Z)
which completes the proof.
-}
baddie : (κ : Kind) (σ : SubstitutionₜNF Δ₁ Δ₂) → 
         reify 
           (eval 
             (subₜ (liftsₜ (liftsₜ {κ = L} (⇑ ∘ σ))) (⇑ (η-norm (` {κ = κ} Z)))) 
             (lifte (lifte idEnv)))
         ≡ η-norm (` {κ = κ} Z) 
baddie κ σ = 
  trans 
    (weaken-⇓² (subₜ (liftsₜ (liftsₜ (⇑ ∘ σ))) (⇑ (η-norm (` {κ = κ} Z))))) 
    (soundness step) 
  where
    step : subₜ (liftsₜ (liftsₜ {κ = L} (⇑ ∘ σ))) (⇑ (η-norm (` {κ = κ} Z))) ≡ₜ (` Z)
    step = subₜ-≡ₜ {σ = liftsₜ (liftsₜ (⇑ ∘ σ))} (η-norm-≡ₜ (` Z))

subst : {σ : SubstitutionₜNF Δ₁ Δ₂} → 
      Substitution Γ₁ Γ₂ σ → 
      Term Γ₁ τ → 
      Term Γ₂ (subₜNF σ τ)
subEvidence : {σ : SubstitutionₜNF Δ₁ Δ₂} → 
              Substitution Γ₁ Γ₂ σ  → 
              {π : Pred (NormalType Δ₁ R[ κ ])} → 
              Evidence Γ₁ π → 
              Evidence Γ₂ (subPredₜNF σ π)
subRecord : {xs : RowLiteral (NormalType Δ₁ ★)}
            {σ : SubstitutionₜNF Δ₁ Δ₂}
            (s : Substitution Γ₁ Γ₂ σ) → 
            Record Γ₁ xs →
            Record Γ₂ (subRowₜNF σ xs)

subst {τ = τ} (s , p) (` x) = s x
subst {σ = σ} s  (`λ {τ₁ = τ₁} {τ₂ = τ₂} M) = 
  `λ {τ₁ = subₜNF σ τ₁} (subst (liftsType {σ = σ} s) M)
subst s (M · N) = subst s M · subst s N
subst {σ = σ} s (Λ {τ = τ} M) = 
  Λ (cast (↻-lifted-subₜNF-eval σ τ) (subst {σ = liftsₜNF σ} (lifts s) M))
subst {σ = σ} s (_·[_] {τ₂ = τ₁} M τ₂) = 
  cast (↻-subₜNF-β σ τ₁ τ₂ ⁻¹) (subst s M ·[ subₜNF σ τ₂ ])
subst {σ = σ} s (In F M) = 
  In (F [ σ ]ₛ) (cast (↻-subₜNF-·′ σ F (μ F)) (subst s M)) 
subst {σ = σ} s (Out F M) = 
  cast (↻-subₜNF-·′ σ F (μ F) ⁻¹) (Out (F [ σ ]ₛ) (subst s M))
subst {σ = σ} s (fix M) = fix (subst s M)
subst {σ = σ} s (# l) = # (subₜNF σ l)
subst s (l Π▹ M) = subst s l Π▹ subst s M
subst s (M Π/ l) = subst s M Π/ subst s l
subst s (l Σ▹ M) = subst s l Σ▹ subst s M
subst s (M Σ/ l) = subst s M Σ/ subst s l
subst {σ = σ} s (_Π▹ne_ {l = l} ℓ M) with subₜNE σ l | subst s ℓ
... | ne l'  | ℓ' = ℓ' Π▹ne subst s M
... | lab l' | ℓ' = ℓ' Π▹ subst s M
subst {σ = σ} s (_Π/ne_ {l = l} M ℓ) with subₜNE σ l | (subst s M) | (subst s ℓ)
... | ne l'  | M' | ℓ' = M'  Π/ne ℓ'
... | lab l' | M' | ℓ' = M' Π/ ℓ'
subst {σ = σ} s (_Σ▹ne_ {l = l} ℓ M) with subₜNE σ l | subst s ℓ
... | ne l'  | ℓ' = ℓ' Σ▹ne subst s M
... | lab l' | ℓ' = ℓ' Σ▹ subst s M
subst {σ = σ} s (_Σ/ne_ {l = l} M ℓ) with subₜNE σ l | (subst s M) | (subst s ℓ)
... | ne l'  | M' | ℓ' = M'  Σ/ne ℓ'
... | lab l' | M' | ℓ' = M' Σ/ ℓ'
subst {Γ₂ = Γ₂} {σ = σ} s (`ƛ {π = π} {τ = τ} M) = `ƛ (subst (liftsPred {σ = σ} s) M)
subst {σ = σ} s (_·⟨_⟩ {κ = κ} {π = π} τ e) = subst s τ ·⟨ (subEvidence s e) ⟩
subst {σ = σ} s (prj M e) = prj (subst s M) (subEvidence s e)
subst {σ = σ} s (inj M e) = inj (subst s M) (subEvidence s e)
subst {σ = σ} s ((M ⊹ N) e) = (subst s M ⊹ subst s N) (subEvidence s e)
subst {σ = σ} s ((M ▿ N) e) = (subst s M ▿ subst s N) (subEvidence s e)
subst {σ = σ} s (syn ρ φ M) = 
  cast (ap Π (↻-subₜNF-$' σ φ ρ ⁻¹)) 
    (syn
      (subₜNF σ ρ)
      (subₜNF σ φ)
      (cast (subₜNF-SynNF φ ρ σ) (subst s M)))
subst {σ = σ} s (ana {κ = κ} ρ φ τ M) = 
  cast ((ap₂ _`→_ (ap Σ (↻-subₜNF-$' σ φ ρ ⁻¹)) refl)) 
    (ana 
      (subₜNF σ ρ)
      (subₜNF σ φ)
      (subₜNF σ τ) 
      (cast (subₜNF-AnaNF φ ρ τ σ) (subst s M)))
subst s ⟨ V ⟩ = ⟨ subRecord s V ⟩ 
subst {σ = σ} s (⟨_▹_⟩via_ {τ} {xs = xs} {ω} l M i) = 
  ⟨ l ▹ subst s M ⟩via (∈-subₜNF σ i)
subst {σ = σ} s (cast pf M) = cast (ap (subₜNF σ) pf) (subst s M) 

subRecord s ∅ = ∅
subRecord s (l ▹ τ ⨾ r) = l ▹ subst s τ ⨾ (subRecord s r)

subEvidence {σ = σ} s {π} (n-incl {xs = xs} {ys} i) = 
  n-incl 
    (⊆-cong _ _ (⇓ᵣ-isMap idEnv) 
    (⊆-cong _ _ (subRowₜ-isMap (⇑ ∘ σ)) 
    (⊆-cong _ _ ⇑ᵣ-isMap i)))
subEvidence {σ = σ} s {π} (n-plus {xs = xs} {ys} {zs} i₁ i₂ i₃ dsj) = 
    n-plus
      (⊆-cong _ _ (⇓ᵣ-isMap idEnv) 
        (⊆-cong _ _ (subRowₜ-isMap (⇑ ∘ σ)) 
        (⊆-cong _ _ ⇑ᵣ-isMap i₁))) 
      (⊆-cong _ _ (⇓ᵣ-isMap idEnv) 
        (⊆-cong _ _ (subRowₜ-isMap (⇑ ∘ σ)) 
        (⊆-cong _ _ ⇑ᵣ-isMap i₂))) 
      (⊆-cong-or _ _ (⇓ᵣ-isMap idEnv) 
        (⊆-cong-or _ _ (subRowₜ-isMap (⇑ ∘ σ)) 
        (⊆-cong-or _ _ ⇑ᵣ-isMap i₃)))
      (Preserves＃ (subRowₜNF σ) (λ xs l → subRowₜNF-∈L {l = l} {xs = xs} σ) xs ys dsj)
subEvidence (s , p) {π} (n-var x) = p x
subEvidence s {π} n-refl = n-refl
subEvidence s {π} (_n-⨾_ e₁ e₂) = _n-⨾_ (subEvidence s e₁) (subEvidence s e₂)
subEvidence s {π} (n-plusL≲ e) = (n-plusL≲ (subEvidence s e))
subEvidence s {π} (n-plusR≲ e) = (n-plusR≲ (subEvidence s e))
subEvidence s {π} n-emptyR = n-emptyR
subEvidence s {π} n-emptyL = n-emptyL
subEvidence {σ = σ} s {π} (n-map≲ {ρ₁ = ρ₁} {ρ₂ = ρ₂} {F = F} e {y} ρ₁-eq ρ₂-eq) 
  rewrite
    ρ₁-eq 
  | ρ₂-eq =
    n-map≲ 
    {F = subₜNF σ F} 
    (subEvidence s e) 
    (↻-subₜNF-$' σ F ρ₁)
    (↻-subₜNF-$' σ F ρ₂)
  
subEvidence {σ = σ} s {π} (n-map· {ρ₁ = ρ₁} {ρ₂ = ρ₂} {ρ₃ = ρ₃} {F = F} e  ρ₁-eq ρ₂-eq ρ₃-eq) 
  rewrite
    ρ₁-eq 
  | ρ₂-eq 
  | ρ₃-eq =
    n-map· 
    {F = subₜNF σ F} 
    (subEvidence s e) 
    (↻-subₜNF-$' σ F ρ₁)
    (↻-subₜNF-$' σ F ρ₂)
    (↻-subₜNF-$' σ F ρ₃)
subEvidence {σ = σ} s (n-complR-inert {ρ₂ = ρ₂} {ρ₁} {nsr} e) with eval (subₜ (⇑ ∘ σ) (⇑ ρ₂)) idEnv | eval (subₜ (⇑ ∘ σ) (⇑ ρ₁)) idEnv | subEvidence s e 
... | φ₁ $ x₁ | φ₂ $ x₂ | ih = n-complR-inert ih
... | φ $ x₁ | x₂ ▹ x₃ | ih = n-complR-inert ih
... | φ $ x₁ | row ρ x₂ | ih = n-complR-inert ih
... | φ $ x₁ | r₁ ∖ r₂ | ih = n-complR-inert ih
... | x₁ ▹ x₂ | φ $ x₃ | ih = n-complR-inert ih
... | x₁ ▹ x₂ | x₃ ▹ x₄ | ih = n-complR-inert ih
... | x₁ ▹ x₂ | row ρ x₃ | ih = n-complR-inert ih
... | x₁ ▹ x₂ | r₁ ∖ r₂ | ih = n-complR-inert ih
... | row ρ x₁ | φ $ x₂ | ih = n-complR-inert ih
... | row ρ ω | l ▹ τ | ih = n-complR-inert ih
... | row ρ x₁ | r₁ ∖ r₂ | ih = n-complR-inert ih
... | r₂ ∖ r₃ | φ $ x₁ | ih = n-complR-inert ih
... | r₂ ∖ r₃ | x₁ ▹ x₂ | ih = n-complR-inert ih
... | r₂ ∖ r₃ | row ρ x₁ | ih = n-complR-inert ih
... | r₂ ∖ r₃ | r₁ ∖ r₄ | ih = n-complR-inert ih
... | row (n , Ρ) ω₄ | row (m , Q) ω₃ | ih = 
  convEnt 
    (ap₃ _·_~_ 
      refl
      (cong-⦅_⦆nf 
        {ω₁ = fromWitness (ordered-∖s (reifyRowOrdered ω₄))} 
        (↻-∖s-∖v Ρ Q)) 
      refl)
    (n-complR ih)
subEvidence {σ = σ} s (n-complL-inert {ρ₂ = ρ₂} {ρ₁} {nsr} e) with eval (subₜ (⇑ ∘ σ) (⇑ ρ₂)) idEnv | eval (subₜ (⇑ ∘ σ) (⇑ ρ₁)) idEnv | subEvidence s e 
... | φ₁ $ x₁ | φ₂ $ x₂ | ih = n-complL-inert ih
... | φ $ x₁ | x₂ ▹ x₃ | ih = n-complL-inert ih
... | φ $ x₁ | row ρ x₂ | ih = n-complL-inert ih
... | φ $ x₁ | r₁ ∖ r₂ | ih = n-complL-inert ih
... | x₁ ▹ x₂ | φ $ x₃ | ih = n-complL-inert ih
... | x₁ ▹ x₂ | x₃ ▹ x₄ | ih = n-complL-inert ih
... | x₁ ▹ x₂ | row ρ x₃ | ih = n-complL-inert ih
... | x₁ ▹ x₂ | r₁ ∖ r₂ | ih = n-complL-inert ih
... | row ρ x₁ | φ $ x₂ | ih = n-complL-inert ih
... | row ρ ω | l ▹ τ | ih = n-complL-inert ih
... | row ρ x₁ | r₁ ∖ r₂ | ih = n-complL-inert ih
... | r₂ ∖ r₃ | φ $ x₁ | ih = n-complL-inert ih
... | r₂ ∖ r₃ | x₁ ▹ x₂ | ih = n-complL-inert ih
... | r₂ ∖ r₃ | row ρ x₁ | ih = n-complL-inert ih
... | r₂ ∖ r₃ | r₁ ∖ r₄ | ih = n-complL-inert ih
... | row (n , Ρ) ω₄ | row (m , Q) ω₃ | ih = 
  convEnt 
    (ap₃ _·_~_ 
      (cong-⦅_⦆nf
        {ω₁ = fromWitness (ordered-∖s (reifyRowOrdered ω₄))} 
        (↻-∖s-∖v Ρ Q)) 
      refl
      refl)
    (n-complL ih)
subEvidence {σ = σ} s (n-complR {xs = xs} {ys} {ωxs = ωxs} {ωys} {ωzs} e) = 
  convEnt 
    (ap₃ _·_~_ 
      refl 
      (cong-⦅_⦆nf
        {ω₁ = fromWitness (ordered-∖s 
               (reifyRowOrdered 
                (⟦ ordered-subRowₜ-⇑ σ (toWitness ωys) ⟧ₒ idEnv)) )} 
        (trans 
           (sym (↻-⇓ᵣ-∖s (subRowₜ (⇑ ∘ σ) (⇑ᵣ ys)) (subRowₜ (⇑ ∘ σ) (⇑ᵣ xs))))
        (trans 
          (ap ⇓ᵣ (sym (↻-subRowₜ-∖s (⇑ ∘ σ) {⇑ᵣ ys} {⇑ᵣ xs}))) 
          (ap ⇓ᵣ (ap (subRowₜ (⇑ ∘ σ)) (sym (↻-⇑ᵣ-∖s ys xs)))))))
      refl) 
    (n-complR (subEvidence s e))
subEvidence {σ = σ} s (n-complL {xs = xs} {ys} {ωxs = ωxs} {ωys} {ωzs} e) = 
  convEnt 
    (ap₃ _·_~_ 
      (cong-⦅_⦆nf 
        {ω₁ = fromWitness (ordered-∖s 
               (reifyRowOrdered 
                (⟦ ordered-subRowₜ-⇑ σ (toWitness ωys) ⟧ₒ idEnv)) )} 
        (trans 
           (sym (↻-⇓ᵣ-∖s (subRowₜ (⇑ ∘ σ) (⇑ᵣ ys)) (subRowₜ (⇑ ∘ σ) (⇑ᵣ xs))))
        (trans 
          (ap ⇓ᵣ (sym (↻-subRowₜ-∖s (⇑ ∘ σ) {⇑ᵣ ys} {⇑ᵣ xs}))) 
          (ap ⇓ᵣ (ap (subRowₜ (⇑ ∘ σ)) (sym (↻-⇑ᵣ-∖s ys xs)))))))
      refl
      refl) 
    (n-complL (subEvidence s e))
subEvidence {σ = σ} s  (cast e v) = cast (ap (subPredₜNF σ) e) (subEvidence s v) 

--------------------------------------------------------------------------------
-- Extending substitutions

extendByTerm : {σ : SubstitutionₜNF Δ₁ Δ₂} → 
               Substitution Γ₁ Γ₂ σ → 
               {τ : NormalType Δ₁ ★} → 
               (M : Term Γ₂ (subₜNF σ τ)) → 
               Substitution (Γ₁ , τ) Γ₂ σ
extendByTerm (s , p) M .terms Z = M 
extendByTerm (s , p) M .terms (S v) = s v
extendByTerm (s , p) M .entailments (T v) = p v

extendByEvidence : 
         {σ : SubstitutionₜNF Δ₁ Δ₂} → 
         Substitution Γ₁ Γ₂ σ → 
         {π : Pred (NormalType Δ₁ R[ κ ])} → 
         (e : Evidence Γ₂ (subPredₜNF σ π)) → 
         Substitution (Γ₁ ,,, π) Γ₂ σ
extendByEvidence (s , p) e .terms (P v) = s v
extendByEvidence (s , p) e .entailments Z = e 
extendByEvidence (s , p) e .entailments (S v) = p v

--------------------------------------------------------------------------------
-- Extending a substitution with a type variable

extendByNormalType : {σ : SubstitutionₜNF Δ₁ Δ₂} → 
                      Substitution Γ₁ Γ₂ σ → 
                      (τ : NormalType Δ₂ κ) → 
                      Substitution (Γ₁ ,, κ) Γ₂ (extendₜNF σ τ)
extendByNormalType {σ = σ} (s , p) τ .terms (K {τ = υ} v) = 
  cast (extendₜNF-weakenₜNF-cancel σ υ {τ} ⁻¹) (s v)
extendByNormalType {σ = σ} (s , p) τ .entailments (K {π = υ} v) = 
  cast (extendPredₜNF-weakenPredₜNF-cancel σ υ {τ} ⁻¹) (p v)


--------------------------------------------------------------------------------
-- The identity substitution

idSubstitution : Substitution Γ Γ idSubst
idSubstitution .terms {τ = τ} α       = cast (subₜNF-id τ ⁻¹) (` α)
idSubstitution .entailments {π = π} v = cast (subPredₜNF-id π ⁻¹) (n-var v)

--------------------------------------------------------------------------------
-- Infix notations

-- I tend to avoid syntax declarations, as agda already supports
-- infix names, and I prefer my notation to be canonical. However, 
-- substitution is a case where I like both and which notation I want
-- is context-sensitive.
subst-syntax : {σ : SubstitutionₜNF Δ₁ Δ₂} → 
             Substitution Γ₁ Γ₂ σ → 
             Term Γ₁ τ → 
             Term Γ₂ (subₜNF σ τ)
subst-syntax = subst

syntax subst-syntax σ M = M [ σ ]
infixl 5 subst-syntax

{-# DISPLAY subst σ M = M [ σ ] #-}

--------------------------------------------------------------------------------
-- β-reduction of a Term by a term

_β[_] : Term (Γ , τ₂) τ₁ → Term Γ τ₂ → Term Γ τ₁
_β[_] {τ₂ = τ₂} {τ₁ = τ₁} M N = 
  cast (subₜNF-id τ₁) 
  (M [ extendByTerm idSubstitution (cast (subₜNF-id τ₂ ⁻¹) N) ])


--------------------------------------------------------------------------------
-- β-reduction of a Term by an entailment

_βπ[_] : ∀ {τ : NormalType Δ ★} {π : Pred (NormalType Δ R[ κ ])} → 
         Term (Γ ,,, π) τ → 
         Evidence Γ π → 
         Term Γ τ
_βπ[_] {τ = τ} {π} M e = 
  cast (subₜNF-id τ) 
    (M [ extendByEvidence idSubstitution (cast (subPredₜNF-id π ⁻¹) e) ])

--------------------------------------------------------------------------------
-- β-reduction of a Term by a type

_β·[_] : ∀ {τ₁ : NormalType (Δ , κ) ★} → 
         Term (Γ ,, κ) τ₁ → 
         (τ₂ : NormalType Δ κ) → Term Γ (τ₁ βₜNF[ τ₂ ])
M β·[ τ₂ ] =  M [ extendByNormalType idSubstitution τ₂ ] 
   
