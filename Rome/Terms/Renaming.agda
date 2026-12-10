{-# OPTIONS --allow-unsolved-metas #-}
module Rome.Terms.Renaming where

open import Rome.Prelude

open import Rome.Kinds.Syntax
open import Rome.Kinds.GVars

open import Rome.Types.Syntax
open import Rome.Types.Renaming
open import Rome.Types.Equivalence
open import Rome.Types.Substitution
open import Rome.Types.Properties.Equivalence
open import Rome.Types.Properties.Renaming

open import Rome.NormalTypes.Syntax
open import Rome.NormalTypes.SynAna
open import Rome.NormalTypes.Renaming
open import Rome.NormalTypes.Substitution
open import Rome.NormalTypes.Properties.Renaming
open import Rome.NormalTypes.Properties.Substitution
-- open import Rome.Rewrites.NormalTypes

open import Rome.NbE.Syntax
open import Rome.NbE.Normalization
open import Rome.NbE.Renaming

open import Rome.Terms.Syntax

open import Rome.Metatheory.Soundness
open import Rome.Metatheory.Consistency
open import Rome.Metatheory.Stability



private
  variable
    Γ Γ₁ Γ₂ Γ₃ : Env Δ
    r : Renamingₜ Δ₁ Δ₂
    τ τ₁ τ₂ : NormalType Δ κ
    
--------------------------------------------------------------------------------
-- Renamings are functions from Term variables to Term variables
-- and from evidence variables to evidence variables

TermRenaming EvidenceRenaming : ∀ (Γ₁ : Env Δ₁) 
                                  (Γ₂ : Env Δ₂) → 
                                  Renamingₜ Δ₁ Δ₂ → Set

TermRenaming Γ₁ Γ₂ r = 
  ∀ {τ : NormalType _ ★} → 
  Var Γ₁ τ → Var Γ₂ (renₜNF r τ)

EvidenceRenaming Γ₁ Γ₂ r = 
  ∀ {κ : Kind} {π : Pred (NormalType _ R[ κ ])} → 
    PVar Γ₁ π → PVar Γ₂ (renPredₜNF r π)

record Renaming 
  (Γ₁ : Env Δ₁) 
  (Γ₂ : Env Δ₂) 
  (r : Renamingₜ Δ₁ Δ₂) : Set where 
  constructor _,_ 
  field 
    terms       : TermRenaming Γ₁ Γ₂ r 
    entailments : EvidenceRenaming Γ₁ Γ₂ r 
open Renaming public 

renType : ∀  {r : Renamingₜ Δ₁ Δ₂} → 
             Renaming Γ₁ Γ₂ r → 
             NormalType Δ₁ κ → 
             NormalType Δ₂ κ
renType {r = r} R = renₜNF r

renPred : ∀ {r : Renamingₜ Δ₁ Δ₂} → 
            Renaming Γ₁ Γ₂ r → 
            Pred (NormalType Δ₁ R[ κ ]) → 
            Pred (NormalType Δ₂ R[ κ ])
renPred {r = r} R = renPredₜNF r

--------------------------------------------------------------------------------
-- Lifting of renamings

lift : Renaming Γ₁ Γ₂ r → {τ : NormalType Δ₁ ★} → Renaming (Γ₁ , τ) (Γ₂ , renₜNF r τ) r
lift (r , p) .terms Z = Z
lift (r , p) .terms (S x) = S (r x)
lift (r , p) .entailments (T x) = T (p x)

liftPVar : Renaming Γ₁ Γ₂ r → {π : Pred (NormalType Δ R[ κ ])} → Renaming (Γ₁ ,,, π) (Γ₂ ,,, renPredₜNF r π) r
liftPVar (r , p) .terms (P x) = P (r x)
liftPVar (r , p) .entailments Z = Z
liftPVar (r , p) .entailments (S x) = S (p x)

liftTVar : Renaming Γ₁ Γ₂ r → Renaming (Γ₁ ,, κ) (Γ₂ ,, κ) (liftₜ r)
liftTVar {r = r} (t , p) .terms (K {τ = τ} x) =  convVar (sym (↻-weakenₜNF-liftₜ-renₜNF r τ)) (K (t x))  
liftTVar {r = r} (t , p) .entailments (K {π = π} x) = convPVar (sym (↻-weakenPredₜNF-liftₜ-renPredₜNF r π)) (K (p x))   

--------------------------------------------------------------------------------
-- Renaming terms

rename : ∀ {τ : NormalType Δ₁ ★} (Ρ : Renaming Γ₁ Γ₂ r) → 
      Term Γ₁ τ →
      Term Γ₂ (renₜNF r τ)

renEvidence : ∀ {π : Pred (NormalType Δ R[ κ ])} (Ρ : Renaming Γ₁ Γ₂ r) → 
      Evidence Γ₁ π →
      Evidence Γ₂ (renPredₜNF r π)
renRecord : ∀ {xs : RowLiteral (NormalType Δ ★)}
            (Ρ : Renaming Γ₁ Γ₂ r) → 
            Record Γ₁ xs →
            Record Γ₂ (renRowₜNF r xs)

--------------------------------------------------------------------------------
-- Renaming definitions

rename (r , p) (` x) = ` (r x)
rename R (`λ M) = `λ (rename (lift R) M)
rename R (M · N) = (rename R M) · (rename R N)
rename R (Λ M) = Λ (rename (liftTVar R) M)
rename {r = r} R (_·[_] {τ₂ = τ₂} M τ₁) = 
  cast (sym (↻-renₜNF-β r τ₂ τ₁)) (rename R M ·[ renₜNF r τ₁ ])
rename {r = r} R (In F M) = 
  In (renType R F) ( cast (↻-renₜNF-·′ r F (μ F)) (rename R M))
rename {r = r} R (Out F M) = 
  cast (↻-renₜNF-·′ r F (μ F) ⁻¹) (Out (renType R F) (rename R M))
rename R (fix M) = fix (rename R M)
rename R (# l) = # (renType R l)
rename R (l Π▹ M) = (rename R l) Π▹ (rename R M)
rename R (l Π▹ne M) = (rename R l) Π▹ne (rename R M)
rename R (M Π/ l) = rename R M Π/ rename R l
rename R (M Π/ne l) = rename R M Π/ne rename R l
rename R (l Σ▹ne M) = (rename R l) Σ▹ne (rename R M)
rename R (l Σ▹ M) = (rename R l) Σ▹ (rename R M)
rename R (M Σ/ne l) = rename R M Σ/ne rename R l
rename R (M Σ/ l) = rename R M Σ/ rename R l
rename R (`ƛ τ) = `ƛ (rename (liftPVar R) τ)
rename R (τ ·⟨ e ⟩) = rename R τ ·⟨ renEvidence R e ⟩
rename {r = r} R (prj m e) = prj (rename R m) (renEvidence R e)
rename {r = r} R (inj m e) = inj (rename R m) (renEvidence R e)
rename {r = r} R ((M ⊹ N) e) = ((rename R M) ⊹ (rename R N)) (renEvidence R e)
rename {r = r} R ((M ▿ N) e) = ((rename R M) ▿ (rename R N)) (renEvidence R e)
rename {r = r} R (syn ρ φ M) = 
  cast 
    (ap Π (↻-ren-⇓-$ r φ ρ)) 
  (syn
    (renₜNF r ρ)
    (renₜNF r φ)  
    (cast (renₜNF-SynNF φ ρ r) (rename R M))) 
rename {Γ₂ = Γ₂} {r = r} R (ana ρ φ τ M) = 
  cast 
    (ap₂ _`→_ 
      (ap Σ (↻-ren-⇓-$ r φ ρ)) 
      refl) 
  (ana 
    (renₜNF r ρ)
    (renₜNF r φ) 
    (renₜNF r τ) 
    (cast (renₜNF-AnaNF φ ρ τ r) (rename R M))) 
rename R ⟨ xs ⟩ = ⟨ renRecord R xs ⟩ 
rename {r = r} R (⟨ l ▹ M ⟩via i) = ⟨ l ▹ (rename R M) ⟩via ∈-renₜNF r i 
rename R (cast pf M) = cast (ap (renₜNF _) pf) (rename R M) 

renRecord {r = r} R ∅ = ∅
renRecord {r = r} R (_▹_⨾_ l M xs) = _▹_⨾_ l (rename R M) (renRecord R xs) 

renEvidence {π} (_ , p) (n-var x) = n-var (p x)
renEvidence {r = φ} {π} R (n-incl {xs = xs} {ys} i) = 
  n-incl (⊆-cong _ _ (renRowₜNF-isMap φ) i )
renEvidence {r = φ} {π} R (n-plus {xs = xs} {ys} {zs} i₁ i₂ i₃ dsj) = 
  n-plus 
    (⊆-cong _ _ (renRowₜNF-isMap φ) i₁) 
    (⊆-cong _ _ (renRowₜNF-isMap φ) i₂)
    (⊆-cong-or _ _ (renRowₜNF-isMap φ) i₃)
    (Preserves＃ (renRowₜNF φ) (λ xs l → renRowₜNF-∈L {l = l} {xs = xs} φ) xs ys dsj)
renEvidence R n-refl = n-refl
renEvidence R (_n-⨾_ e₁ e₂) = _n-⨾_ (renEvidence R e₁) (renEvidence R e₂)
renEvidence R (n-plusL≲ e) = n-plusL≲ (renEvidence R e)
renEvidence R (n-plusR≲ e) = n-plusR≲ (renEvidence R e)
renEvidence R n-emptyR = n-emptyR
renEvidence R n-emptyL = n-emptyL
renEvidence {Γ₂ = Γ₂} {r = r} R (n-map≲ {ρ₁ = ρ₁} {ρ₂} {F} e eq-ρ₁ eq-ρ₂) 
  rewrite 
    eq-ρ₁ 
  | eq-ρ₂
  = n-map≲ 
    {F = renₜNF r F} 
    (renEvidence R e) 
    (sym (↻-ren-⇓-$ r F ρ₁))
    (sym (↻-ren-⇓-$ r F ρ₂))
renEvidence {r = r} R (n-map· {ρ₁ = ρ₁} {ρ₂} {ρ₃} {F} e eq-ρ₁ eq-ρ₂ eq-ρ₃)
  rewrite 
    eq-ρ₁ 
  | eq-ρ₂
  | eq-ρ₃
  = n-map· 
    {F = renₜNF r F} 
    (renEvidence R e) 
    (sym (↻-ren-⇓-$ r F ρ₁))
    (sym (↻-ren-⇓-$ r F ρ₂)) 
    (sym (↻-ren-⇓-$ r F ρ₃)) 
renEvidence {r = r} R (n-complR-inert {ρ₂ = ρ₂} {ρ₁} {nsr} e) = n-complR-inert (renEvidence R e)
renEvidence {r = r} R (n-complR {xs = xs} {ys} {ωxs = ωxs} {ωys} {ωzs = ωzs} e) = 
  convEnt 
  (ap₃ _·_~_ refl 
    (cong-⦅_⦆nf
      {ω₁ = fromWitness (ordered-∖s (orderedRenRowₜNF r ys (toWitness ωys)))} 
      (sym (↻-renRowₜNF-∖s r {ys} {xs}))) 
    refl) 
  (n-complR (renEvidence R e))

renEvidence {r = r} R (n-complL-inert {ρ₂ = ρ₂} {ρ₁} {nsr} e) = n-complL-inert (renEvidence R e)
renEvidence {r = r} R (n-complL {xs = xs} {ys} {ωys = ωys} {ωzs = ωzs} e) = 
  convEnt 
  (ap₃ _·_~_ 
    (cong-⦅_⦆nf
      {ω₁ = fromWitness (ordered-∖s (orderedRenRowₜNF r ys (toWitness ωys)))} 
      (sym (↻-renRowₜNF-∖s r {ys} {xs}))) 
    refl
    refl) 
  (n-complL (renEvidence R e))
renEvidence {r = r} R (cast e v) = cast (ap (renPredₜNF r) e) (renEvidence R v) 

--------------------------------------------------------------------------------
-- Weakening is a special case of renaming (but we must convert types)

weakenTermByType : Term Γ τ₁ → Term (Γ , τ₂) τ₁
weakenTermByType {τ₁ = τ₁} = 
  conv (renₜNF-id _) ∘ rename (convVar (sym (renₜNF-id _)) ∘ S , convPVar (sym (renₜNF-id-pred _)) ∘ T)

weakenTermByKind : ∀ {τ : NormalType Δ ★} → 
                     Term Γ τ → Term (Γ ,, κ) (weakenₜNF τ)
weakenTermByKind = rename (K , K)

weakenTermByPred : ∀ {τ : NormalType Δ ★} {π : Pred (NormalType Δ R[ κ ])} → 
                     Term Γ τ → Term (Γ ,,, π) τ
weakenTermByPred {Γ = Γ} {τ = τ} {π} = 
    conv (renₜNF-id _)
  ∘ rename (convVar (sym (renₜNF-id _)) ∘ P , convPVar (sym (renₜNF-id-pred _)) ∘ S)

--------------------------------------------------------------------------------
-- Weakening of an entailment

weakenEntByType : ∀ {π : Pred (NormalType Δ R[ κ ])} → Evidence Γ π → Evidence (Γ , τ) π 
weakenEntByType {π = π} =  
    convEnt (renₜNF-id-pred _) 
  ∘ renEvidence (convVar (sym (renₜNF-id _) ) ∘ S , convPVar (sym (renₜNF-id-pred _)) ∘ T)

weakenEntByKind : ∀ {π : Pred (NormalType Δ R[ κ₁ ])} → Evidence Γ π → Evidence (Γ ,, κ₂) (weakenPredₜNF π)
weakenEntByKind = renEvidence (K , K)

weakenEntByPred : ∀ {π₁ : Pred (NormalType Δ R[ κ₁ ])} {π₂ : Pred (NormalType Δ R[ κ₂ ])} → Evidence Γ π₁ → Evidence (Γ ,,, π₂) π₁
weakenEntByPred = 
    convEnt (renₜNF-id-pred _) 
  ∘ renEvidence (convVar (sym (renₜNF-id _) ) ∘ P , convPVar (sym (renₜNF-id-pred _)) ∘ S)
