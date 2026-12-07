{-# OPTIONS --allow-unsolved-metas #-}
module ROmega.Terms.Renaming where

open import ROmega.Prelude

open import ROmega.Kinds.Syntax
open import ROmega.Kinds.GVars

open import ROmega.Types.Syntax
open import ROmega.Types.SynAna
open import ROmega.Types.Renaming 
open import ROmega.Types.Substitution
open import ROmega.Types.Properties.Renaming

open import ROmega.NormalTypes.Syntax
open import ROmega.NormalTypes.SynAna0
open import ROmega.NormalTypes.SynAna
open import ROmega.NormalTypes.Renaming
open import ROmega.NormalTypes.Substitution
open import ROmega.NormalTypes.Properties.Renaming
open import ROmega.NormalTypes.Properties.Substitution
-- open import ROmega.Rewrites.NormalTypes

open import ROmega.NbE.Syntax
open import ROmega.NbE.Normalization
open import ROmega.NbE.Renaming


open import ROmega.Types.Equivalence
open import ROmega.Types.Properties.Equivalence

open import ROmega.Types.Renaming

open import ROmega.Terms.Syntax

open import ROmega.Metatheory.NbE.Soundness
open import ROmega.Metatheory.NbE.Consistency
open import ROmega.Metatheory.NbE.Stability



private
  variable
    Γ Γ₁ Γ₂ Γ₃ : Env Δ ιΓ
    ρ : Renamingₜ Δ₁ Δ₂
    τ τ₁ τ₂ : NormalType Δ κ
    
--------------------------------------------------------------------------------
-- Renamings are functions from Term variables to Term variables
-- and from evidence variables to evidence variables

TermRenaming EvidenceRenaming : ∀ (Γ₁ : Env Δ₁ ιΓ₁) 
                                  (Γ₂ : Env Δ₂ ιΓ₂) → 
                                  Renamingₜ Δ₁ Δ₂ → Set

TermRenaming Γ₁ Γ₂ r = 
  ∀ {ι} {τ : NormalType _ (★ {ι})} → 
  Var Γ₁ τ → Var Γ₂ (renₜNF r τ)

EvidenceRenaming Γ₁ Γ₂ r = 
  ∀ {ικ} {κ : Kind ικ} {π : NormalPred _ R[ κ ]} → 
    PVar Γ₁ π → PVar Γ₂ (renPredₜNF r π)

record Renaming 
  (Γ₁ : Env Δ₁ ιΓ₁) 
  (Γ₂ : Env Δ₂ ιΓ₂) 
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
            NormalPred Δ₁ R[ κ ] → 
            NormalPred Δ₂ R[ κ ]
renPred {r = r} R = renPredₜNF r

--------------------------------------------------------------------------------
-- Lifting of renamings

lift : Renaming Γ₁ Γ₂ ρ → {τ : NormalType Δ₁ (★ {ι})} → Renaming (Γ₁ , τ) (Γ₂ , renₜNF ρ τ) ρ
lift (r , p) .terms Z = Z
lift (r , p) .terms (S x) = S (r x)
lift (r , p) .entailments (T x) = T (p x)

liftPVar : Renaming Γ₁ Γ₂ ρ → {π : NormalPred Δ R[ κ ]} → Renaming (Γ₁ ,,, π) (Γ₂ ,,, renPredₜNF ρ π) ρ
liftPVar (r , p) .terms (P x) = P (r x)
liftPVar (r , p) .entailments Z = Z
liftPVar (r , p) .entailments (S x) = S (p x)

liftTVar : Renaming Γ₁ Γ₂ ρ → Renaming (Γ₁ ,, κ) (Γ₂ ,, κ) (liftₜ ρ)
liftTVar {ρ = ρ} (r , p) .terms (K {τ = τ} x) =  convVar (sym (↻-weakenₜNF-liftₜ-renₜNF ρ τ)) (K (r x))   -- K (r x) 
liftTVar {ρ = ρ} (r , p) .entailments (K {π = π} x) = convPVar (sym (↻-weakenPredₜNF-liftₜ-renPredₜNF ρ π)) (K (p x))    -- K (p x) 

--------------------------------------------------------------------------------
-- Renaming terms

ren : ∀ {τ : NormalType Δ₁ (★ {ι})} (Ρ : Renaming Γ₁ Γ₂ ρ) → 
      Term Γ₁ τ →
      Term Γ₂ (renₜNF ρ τ)

renEvidence : ∀ {π : NormalPred Δ R[ κ ]} (Ρ : Renaming Γ₁ Γ₂ ρ) → 
      Evidence Γ₁ π →
      Evidence Γ₂ (renPredₜNF ρ π)
renRecord : ∀ {xs : RowLiteral (NormalType Δ (★ {ι}))}
            (Ρ : Renaming Γ₁ Γ₂ ρ) → 
            Record Γ₁ xs →
            Record Γ₂ (renRowₜNF ρ xs)

--------------------------------------------------------------------------------
-- Renaming definitions

ren (r , p) (` x) = ` (r x)
ren R (`λ M) = `λ (ren (lift R) M)
ren R (M · N) = (ren R M) · (ren R N)
ren R (Λ M) = Λ (ren (liftTVar R) M)
ren {ρ = ρ} R (_·[_] {τ₂ = τ₂} M τ₁) = cast (sym (↻-renₜNF-β ρ τ₂ τ₁)) (ren R M ·[ renₜNF ρ τ₁ ])
ren R (# l) = # (renType R l)
ren R (l Π▹ M) = (ren R l) Π▹ (ren R M)
ren R (l Π▹ne M) = (ren R l) Π▹ne (ren R M)
ren R (M Π/ l) = ren R M Π/ ren R l
ren R (M Π/ne l) = ren R M Π/ne ren R l
ren R (l Σ▹ne M) = (ren R l) Σ▹ne (ren R M)
ren R (l Σ▹ M) = (ren R l) Σ▹ (ren R M)
ren R (M Σ/ne l) = ren R M Σ/ne ren R l
ren R (M Σ/ l) = ren R M Σ/ ren R l
ren R (`ƛ τ) = `ƛ (ren (liftPVar R) τ)
ren R (τ ·⟨ e ⟩) = ren R τ ·⟨ renEvidence R e ⟩
ren {ρ = ρ} R (prj m e) = prj (ren R m) (renEvidence R e)
ren {ρ = ρ} R (inj m e) = inj (ren R m) (renEvidence R e)
ren {ρ = ρ} R ((M ⊹ N) e) = ((ren R M) ⊹ (ren R N)) (renEvidence R e)
ren {ρ = ρ} R ((M ▿ N) e) = ((ren R M) ▿ (ren R N)) (renEvidence R e)
ren {ρ = r} R (syn ρ φ M) = 
  cast 
    (ap Π (↻-ren-⇓-$ r φ ρ)) 
  (syn
    (renₜNF r ρ)
    (renₜNF r φ)  
    (cast (renₜNF-SynNF φ ρ r) (ren R M))) 
ren {ρ = r} R (syn₀ ρ M) = 
  syn₀ 
    (renₜNF r ρ) 
    (cast (renₜNF-SynNF₀ ρ r) (ren R M)) 
ren {Γ₂ = Γ₂} {ρ = r} R (ana ρ φ τ M) = 
  cast 
    (ap₂ _`→_ 
      (ap Σ (↻-ren-⇓-$ r φ ρ)) 
      refl) 
  (ana 
    (renₜNF r ρ)
    (renₜNF r φ) 
    (renₜNF r τ) 
    (cast (renₜNF-AnaNF φ ρ τ r) (ren R M))) 
ren {Γ₂ = Γ₂} {ρ = r} R (ana₀ ρ τ M) = 
  ana₀ 
    (renₜNF r ρ) 
    (renₜNF r τ) 
    (cast (renₜNF-AnaNF₀ ρ τ r) (ren R M))
ren R ⟨ xs ⟩ = ⟨ renRecord R xs ⟩ 
ren {ρ = r} R (⟨ l ▹ M ⟩via i) = ⟨ l ▹ (ren R M) ⟩via ∈-renₜNF r i 
ren R (cast pf M) = cast (ap (renₜNF _) pf) (ren R M) 

renRecord {ρ = r} R ∅ = ∅
renRecord {ρ = r} R (_▹_⨾_ l M xs) = _▹_⨾_ l (ren R M) (renRecord R xs)

renEvidence {ρ = ρ} {π} (r , p) (n-var x) = n-var (p x)
renEvidence {ρ = φ} {π} R (n-incl {xs = xs} {ys} i) = 
  n-incl (⊆-cong _ _ (renRowₜNF-isMap φ) i )
renEvidence {ρ = φ} {π} R (n-plus {xs = xs} {ys} {zs} i₁ i₂ i₃ dsj) = 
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
renEvidence {Γ₂ = Γ₂} {ρ = ρ} R (n-map≲ {ρ₁ = ρ₁} {ρ₂} {F} e eq-ρ₁ eq-ρ₂) 
  rewrite 
    eq-ρ₁ 
  | eq-ρ₂
  = n-map≲ 
    {F = renₜNF ρ F} 
    (renEvidence R e) 
    (sym (↻-ren-⇓-$ ρ F ρ₁))
    (sym (↻-ren-⇓-$ ρ F ρ₂))
renEvidence {ρ = ρ} R (n-map· {ρ₁ = ρ₁} {ρ₂} {ρ₃} {F} e eq-ρ₁ eq-ρ₂ eq-ρ₃)
  rewrite 
    eq-ρ₁ 
  | eq-ρ₂
  | eq-ρ₃
  = n-map· 
    {F = renₜNF ρ F} 
    (renEvidence R e) 
    (sym (↻-ren-⇓-$ ρ F ρ₁))
    (sym (↻-ren-⇓-$ ρ F ρ₂)) 
    (sym (↻-ren-⇓-$ ρ F ρ₃)) 
renEvidence {ρ = ρ} R (n-complR-inert {ρ₂ = ρ₂} {ρ₁} {nsr} e) = n-complR-inert (renEvidence R e)
renEvidence {ρ = r} R (n-complR {xs = xs} {ys} {ωxs = ωxs} {ωys} {ωzs = ωzs} e) = 
  convEnt 
  (ap₃ _∙_~_ refl 
    (cong-⦅⦆ 
      {wf₁ = fromWitness (ordered-∖s (orderedRenRowₜNF r ys (toWitness ωys)))} 
      (sym (↻-renRowₜNF-∖s r {ys} {xs}))) 
    refl) 
  (n-complR (renEvidence R e))

renEvidence {ρ = ρ} R (n-complL-inert {ρ₂ = ρ₂} {ρ₁} {nsr} e) = n-complL-inert (renEvidence R e)
renEvidence {ρ = r} R (n-complL {xs = xs} {ys} {ωys = ωys} {ωzs = ωzs} e) = 
  convEnt 
  (ap₃ _∙_~_ 
    (cong-⦅⦆ 
      {wf₁ = fromWitness (ordered-∖s (orderedRenRowₜNF r ys (toWitness ωys)))} 
      (sym (↻-renRowₜNF-∖s r {ys} {xs}))) 
    refl
    refl) 
  (n-complL (renEvidence R e))
renEvidence {ρ = ρ} R (cast e v) = cast (ap (renPredₜNF ρ) e) (renEvidence R v) 

--------------------------------------------------------------------------------
-- Weakening is a special case of renaming (but we must convert types)

weakenTermByType : Term Γ τ₁ → Term (Γ , τ₂) τ₁
weakenTermByType {τ₁ = τ₁} = 
  conv (renₜNF-id _) ∘ ren (convVar (sym (renₜNF-id _)) ∘ S , convPVar (sym (renₜNF-id-pred _)) ∘ T)

weakenTermByKind : ∀ {τ : NormalType Δ (★ {ι})} → 
                     Term Γ τ → Term (Γ ,, κ) (weakenₜNF τ)
weakenTermByKind = ren (K , K)

weakenTermByPred : ∀ {τ : NormalType Δ (★ {ι})} {π : NormalPred Δ R[ κ ]} → 
                     Term Γ τ → Term (Γ ,,, π) τ
weakenTermByPred {Γ = Γ} {τ = τ} {π} = 
    conv (renₜNF-id _)
  ∘ ren (convVar (sym (renₜNF-id _)) ∘ P , convPVar (sym (renₜNF-id-pred _)) ∘ S)
-- ren {ρ = id} (P , S)

--------------------------------------------------------------------------------
-- Weakening of an entailment

weakenEntByType : ∀ {π : NormalPred Δ R[ κ ]} → Evidence Γ π → Evidence (Γ , τ) π 
weakenEntByType {π = π} =  
    convEnt (renₜNF-id-pred _) 
  ∘ renEvidence (convVar (sym (renₜNF-id _) ) ∘ S , convPVar (sym (renₜNF-id-pred _)) ∘ T)

weakenEntByKind : ∀ {π : NormalPred Δ R[ κ₁ ]} → Evidence Γ π → Evidence (Γ ,, κ₂) (weakenPredₜNF π)
weakenEntByKind = renEvidence (K , K)

weakenEntByPred : ∀ {π₁ : NormalPred Δ R[ κ₁ ]} {π₂ : NormalPred Δ R[ κ₂ ]} → Evidence Γ π₁ → Evidence (Γ ,,, π₂) π₁
weakenEntByPred = 
    convEnt (renₜNF-id-pred _) 
  ∘ renEvidence (convVar (sym (renₜNF-id _) ) ∘ P , convPVar (sym (renₜNF-id-pred _)) ∘ S)
