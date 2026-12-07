{-# OPTIONS --allow-unsolved-metas #-}
module ROmega.Terms.Substitution where

open import ROmega.Prelude hiding ([_]) 

open import ROmega.Kinds.Syntax
open import ROmega.Kinds.GVars


open import ROmega.Types.Syntax
open import ROmega.Types.Renaming
open import ROmega.Types.SynAna hiding (doublelifts)
open import ROmega.Types.Substitution
open import ROmega.Types.Equivalence 
open import ROmega.Types.Properties.Substitution
open import ROmega.Types.Properties.Equivalence

open import ROmega.NormalTypes.Syntax
-- open import ROmega.Rewrites.NormalTypes
open import ROmega.NormalTypes.Renaming
open import ROmega.NormalTypes.SynAna
open import ROmega.NormalTypes.SynAna0
open import ROmega.NormalTypes.Substitution
open import ROmega.NormalTypes.Properties.Renaming
open import ROmega.NormalTypes.Properties.Substitution

open import ROmega.NbE.Syntax
open import ROmega.NbE.Normalization 
open import ROmega.NbE.Renaming

open import ROmega.Metatheory.NbE.Soundness
open import ROmega.Metatheory.NbE.Consistency
open import ROmega.Metatheory.NbE.Stability

open import ROmega.Terms.Syntax
open import ROmega.Terms.Entailment
open import ROmega.Terms.GVars
open import ROmega.Terms.Renaming



--------------------------------------------------------------------------------
-- Term and entailmEvidence substitutions
                           
TermSubstitution EvidenceSubstitution : ∀ {ιΓ₁} {ιΓ₂} {Δ₁ : KEnv ιΔ₁} {Δ₂ : KEnv ιΔ₂} 
               (Γ₁ : Env Δ₁ ιΓ₁) (Γ₂ : Env Δ₂ ιΓ₂) → 
               SubstitutionₜNF Δ₁ Δ₂ → Set
TermSubstitution Γ₁ Γ₂ σ = ∀ {ι} {τ : NormalType _ (★ {ι})} → Var Γ₁ τ → Term Γ₂ (subₜNF σ τ)

EvidenceSubstitution Γ₁ Γ₂ σ = ∀ {ικ}{κ : Kind ικ} {π : NormalPred _ R[ κ ]} → 
                               PVar Γ₁ π → Evidence Γ₂ (subPredₜNF σ π)

record Substitution 
  (Γ₁ : Env Δ₁ ιΓ₁) 
  (Γ₂ : Env Δ₂ ιΓ₂) 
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
        Substitution Γ₁ Γ₂ σ → {τ : NormalType _ (★ {ι})} → Substitution (Γ₁ , τ) (Γ₂ , subₜNF σ τ) σ
liftsType (σₜ , σₑ) .terms Z     =  ` Z 
liftsType (σₜ , σₑ) .terms (S x) =  weakenTermByType (σₜ x)
liftsType (σₜ , σₑ) .entailments (T x) = weakenEntByType (σₑ x)

liftsPred : ∀ {σ : SubstitutionₜNF _ _} →
            Substitution Γ₁ Γ₂ σ → {π : NormalPred _ R[ κ ]} → Substitution (Γ₁ ,,, π) (Γ₂ ,,, subPredₜNF σ π) σ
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
  weaken-⇓ : ∀ {κ' : Kind ικ'}(τ : Type (Δ₁ ,, κ') κ) → 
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
baddie : (κ : Kind ικ) (σ : SubstitutionₜNF Δ₁ Δ₂) → 
         reify 
           (eval 
             (subₜ (liftsₜ (liftsₜ {κ = L {ℓ}} (⇑ ∘ σ))) (⇑ (η-norm (` {κ = κ} Z)))) 
             (lifte (lifte idEnv)))
         ≡ η-norm (` {κ = κ} Z) 
baddie κ σ = 
  trans 
    (weaken-⇓² (subₜ (liftsₜ (liftsₜ (⇑ ∘ σ))) (⇑ (η-norm (` {κ = κ} Z))))) 
    (soundness step) 
  where
    step : subₜ (liftsₜ (liftsₜ {κ = L {ℓ}} (⇑ ∘ σ))) (⇑ (η-norm (` {κ = κ} Z))) ≡ₜ (` Z)
    step = subₜ-≡ₜ {σ = liftsₜ (liftsₜ (⇑ ∘ σ))} (η-norm-≡ₜ (` Z))

sub : {σ : SubstitutionₜNF Δ₁ Δ₂} → 
      Substitution Γ₁ Γ₂ σ → 
      Term Γ₁ τ → 
      Term Γ₂ (subₜNF σ τ)
subEvidence : {σ : SubstitutionₜNF Δ₁ Δ₂} → 
              Substitution Γ₁ Γ₂ σ  → 
              {π : NormalPred Δ₁ R[ κ ]} → 
              Evidence Γ₁ π → 
              Evidence Γ₂ (subPredₜNF σ π)
subRecord : {xs : RowLiteral (NormalType Δ₁ (★ {ι}))}
            {σ : SubstitutionₜNF Δ₁ Δ₂}
            (s : Substitution Γ₁ Γ₂ σ) → 
            Record Γ₁ xs →
            Record Γ₂ (subRowₜNF σ xs)

sub {τ = τ} (s , p) (` x) = s x
sub {σ = σ} s  (`λ {τ₁ = τ₁} {τ₂ = τ₂} M) = 
  `λ {τ₁ = subₜNF σ τ₁} (sub (liftsType {σ = σ} s) M)
sub s (M · N) = sub s M · sub s N
sub {σ = σ} s (Λ {τ = τ} M) = 
  Λ (cast (↻-lifted-subₜNF-eval σ τ) (sub {σ = liftsₜNF σ} (lifts s) M))
sub {σ = σ} s (_·[_] {τ₂ = τ₁} M τ₂) = 
  cast (↻-subₜNF-β σ τ₁ τ₂ ⁻¹) (sub s M ·[ subₜNF σ τ₂ ])
sub {σ = σ} s (# l) = # (subₜNF σ l)
sub s (l Π▹ M) = sub s l Π▹ sub s M
sub s (M Π/ l) = sub s M Π/ sub s l
sub s (l Σ▹ M) = sub s l Σ▹ sub s M
sub s (M Σ/ l) = sub s M Σ/ sub s l
sub {σ = σ} s (_Π▹ne_ {l = l} ℓ M) with subₜNE σ l | sub s ℓ
... | ne l'  | ℓ' = ℓ' Π▹ne sub s M
... | lab l' | ℓ' = ℓ' Π▹ sub s M
sub {σ = σ} s (_Π/ne_ {l = l} M ℓ) with subₜNE σ l | (sub s M) | (sub s ℓ)
... | ne l'  | M' | ℓ' = M'  Π/ne ℓ'
... | lab l' | M' | ℓ' = M' Π/ ℓ'
sub {σ = σ} s (_Σ▹ne_ {l = l} ℓ M) with subₜNE σ l | sub s ℓ
... | ne l'  | ℓ' = ℓ' Σ▹ne sub s M
... | lab l' | ℓ' = ℓ' Σ▹ sub s M
sub {σ = σ} s (_Σ/ne_ {l = l} M ℓ) with subₜNE σ l | (sub s M) | (sub s ℓ)
... | ne l'  | M' | ℓ' = M'  Σ/ne ℓ'
... | lab l' | M' | ℓ' = M' Σ/ ℓ'
sub {Γ₂ = Γ₂} {σ = σ} s (`ƛ {π = π} {τ = τ} M) = `ƛ (sub (liftsPred {σ = σ} s) M)
sub {σ = σ} s (_·⟨_⟩ {κ = κ} {π = π} τ e) = sub s τ ·⟨ (subEvidence s e) ⟩
sub {σ = σ} s (prj M e) = prj (sub s M) (subEvidence s e)
sub {σ = σ} s (inj M e) = inj (sub s M) (subEvidence s e)
sub {σ = σ} s ((M ⊹ N) e) = (sub s M ⊹ sub s N) (subEvidence s e)
sub {σ = σ} s ((M ▿ N) e) = (sub s M ▿ sub s N) (subEvidence s e)
-- #HOLE[substitution over syn]
sub {σ = σ} s (syn ρ φ M) = 
  cast (ap Π (↻-subₜNF-$' σ φ ρ ⁻¹)) 
    (syn
      (subₜNF σ ρ)
      (subₜNF σ φ)
      (cast (subₜNF-SynNF φ ρ σ) (sub s M)))
sub {σ = σ} s (ana {κ = κ} {ι₁ = ι₁} {ι₂ = ι₂} ρ φ τ M) = 
  cast ((ap₂ _`→_ (ap Σ (↻-subₜNF-$' σ φ ρ ⁻¹)) refl)) 
    (ana 
      (subₜNF σ ρ)
      (subₜNF σ φ)
      (subₜNF σ τ) 
      (cast (subₜNF-AnaNF φ ρ τ σ) (sub s M)))
sub {σ = σ} s (ana₀ ρ τ M) = 
  ana₀ 
    (subₜNF σ ρ)
    (subₜNF σ τ) 
    (cast (subₜNF-AnaNF₀ ρ τ σ) (sub s M))
sub {σ = σ} s (syn₀ ρ M) = 
  syn₀ 
    (subₜNF σ ρ) 
    (cast (subₜNF-SynNF₀ ρ σ) (sub s M))    
sub s ⟨ V ⟩ = ⟨ subRecord s V ⟩ 
sub {σ = σ} s (⟨_▹_⟩via_ {τ} {xs = xs} {ω} l M i) = 
  ⟨ l ▹ sub s M ⟩via (∈-subₜNF σ i)
sub {σ = σ} s (cast pf M) = cast (ap (subₜNF σ) pf) (sub s M) 

subRecord s ∅ = ∅
subRecord s (l ▹ τ ⨾ r) = l ▹ sub s τ ⨾ (subRecord s r)

subEvidence {σ = σ} s {π} (n-incl {xs = xs} {ys} i) = 
  n-incl 
    (⊆-cong _ _ (⇓ρ-isMap idEnv) 
    (⊆-cong _ _ (subRowₜ-isMap (⇑ ∘ σ)) 
    (⊆-cong _ _ ⇑ρ-isMap i)))
subEvidence {σ = σ} s {π} (n-plus {xs = xs} {ys} {zs} i₁ i₂ i₃ dsj) = 
    n-plus
      (⊆-cong _ _ (⇓ρ-isMap idEnv) 
        (⊆-cong _ _ (subRowₜ-isMap (⇑ ∘ σ)) 
        (⊆-cong _ _ ⇑ρ-isMap i₁))) 
      (⊆-cong _ _ (⇓ρ-isMap idEnv) 
        (⊆-cong _ _ (subRowₜ-isMap (⇑ ∘ σ)) 
        (⊆-cong _ _ ⇑ρ-isMap i₂))) 
      (⊆-cong-or _ _ (⇓ρ-isMap idEnv) 
        (⊆-cong-or _ _ (subRowₜ-isMap (⇑ ∘ σ)) 
        (⊆-cong-or _ _ ⇑ρ-isMap i₃)))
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
    (ap₃ _∙_~_ 
      refl
      (cong-⦅⦆ 
        {wf₁ = fromWitness (ordered-∖s (reifyRowOrdered _ ω₄))} 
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
    (ap₃ _∙_~_ 
      (cong-⦅⦆ 
        {wf₁ = fromWitness (ordered-∖s (reifyRowOrdered _ ω₄))} 
        (↻-∖s-∖v Ρ Q)) 
      refl
      refl)
    (n-complL ih)
subEvidence {σ = σ} s (n-complR {xs = xs} {ys} {ωxs = ωxs} {ωys} {ωzs} e) = 
  convEnt 
    (ap₃ _∙_~_ 
      refl 
      (cong-⦅⦆ 
        {wf₁ = fromWitness (ordered-∖s 
               (reifyRowOrdered _ (evalRowOrdered (subRowₜ (⇑ ∘ σ) (⇑ρ ys)) idEnv 
               (ordered-subRowₜ-⇑ σ (toWitness ωys)))) )} 
        (trans 
           (sym (↻-⇓ρ-∖s (subRowₜ (⇑ ∘ σ) (⇑ρ ys)) (subRowₜ (⇑ ∘ σ) (⇑ρ xs))))
        (trans 
          (ap ⇓ρ (sym (↻-subRowₜ-∖s (⇑ ∘ σ) {⇑ρ ys} {⇑ρ xs}))) 
          (ap ⇓ρ (ap (subRowₜ (⇑ ∘ σ)) (sym (↻-⇑ρ-∖s ys xs)))))))
      refl) 
    (n-complR (subEvidence s e))
subEvidence {σ = σ} s (n-complL {xs = xs} {ys} {ωxs = ωxs} {ωys} {ωzs} e) = 
  convEnt 
    (ap₃ _∙_~_ 
      (cong-⦅⦆ 
        {wf₁ = fromWitness (ordered-∖s 
               (reifyRowOrdered _ (evalRowOrdered (subRowₜ (⇑ ∘ σ) (⇑ρ ys)) idEnv 
               (ordered-subRowₜ-⇑ σ (toWitness ωys)))) )} 
        (trans 
           (sym (↻-⇓ρ-∖s (subRowₜ (⇑ ∘ σ) (⇑ρ ys)) (subRowₜ (⇑ ∘ σ) (⇑ρ xs))))
        (trans 
          (ap ⇓ρ (sym (↻-subRowₜ-∖s (⇑ ∘ σ) {⇑ρ ys} {⇑ρ xs}))) 
          (ap ⇓ρ (ap (subRowₜ (⇑ ∘ σ)) (sym (↻-⇑ρ-∖s ys xs)))))))
      refl
      refl) 
    (n-complL (subEvidence s e))
subEvidence {σ = σ} s  (cast e v) = cast (ap (subPredₜNF σ) e) (subEvidence s v) 

--------------------------------------------------------------------------------
-- Extending substitutions

extendByTerm : {σ : SubstitutionₜNF Δ₁ Δ₂} → 
               Substitution Γ₁ Γ₂ σ → 
               {τ : NormalType Δ₁ (★ {ι})} → 
               (M : Term Γ₂ (subₜNF σ τ)) → 
               Substitution (Γ₁ , τ) Γ₂ σ
extendByTerm (s , p) M .terms Z = M 
extendByTerm (s , p) M .terms (S v) = s v
extendByTerm (s , p) M .entailments (T v) = p v

extendByEvidence : 
         {σ : SubstitutionₜNF Δ₁ Δ₂} → 
         Substitution Γ₁ Γ₂ σ → 
         {π : NormalPred Δ₁ R[ κ ]} → 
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
sub-syntax : {σ : SubstitutionₜNF Δ₁ Δ₂} → 
             Substitution Γ₁ Γ₂ σ → 
             Term Γ₁ τ → 
             Term Γ₂ (subₜNF σ τ)
sub-syntax = sub

syntax sub-syntax σ M = M [ σ ]
infixl 5 sub-syntax

{-# DISPLAY sub σ M = M [ σ ] #-}

--------------------------------------------------------------------------------
-- β-reduction of a Term by a term

_β[_] : Term (Γ , τ₂) τ₁ → Term Γ τ₂ → Term Γ τ₁
_β[_] {τ₂ = τ₂} {τ₁ = τ₁} M N = 
  cast (subₜNF-id τ₁) 
  (M [ extendByTerm idSubstitution (cast (subₜNF-id τ₂ ⁻¹) N) ])


--------------------------------------------------------------------------------
-- β-reduction of a Term by an entailment

_βπ[_] : ∀ {τ : NormalType Δ (★ {ι})} {π : NormalPred Δ R[ κ ]} → 
         Term (Γ ,,, π) τ → 
         Evidence Γ π → 
         Term Γ τ
_βπ[_] {τ = τ} {π} M e = 
  cast (subₜNF-id τ) 
    (M [ extendByEvidence idSubstitution (cast (subPredₜNF-id π ⁻¹) e) ])

--------------------------------------------------------------------------------
-- β-reduction of a Term by a type

_β·[_] : ∀ {τ₁ : NormalType (Δ ,, κ) (★ {ι})} → 
         Term (Γ ,, κ) τ₁ → (τ₂ : NormalType Δ κ) → Term Γ (τ₁ βₜNF[ τ₂ ])
M β·[ τ₂ ] =  M [ extendByNormalType idSubstitution τ₂ ] 
   
