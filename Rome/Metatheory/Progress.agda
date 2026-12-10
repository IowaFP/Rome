{-# OPTIONS --allow-unsolved-metas #-}
module Rome.Metatheory.Progress where

open import Rome.Prelude
open import Rome.Kinds
open import Rome.Types
open import Rome.NormalTypes
open import Rome.NbE 

import Rome.NormalTypes.Syntax as NTypes
open import Rome.NormalTypes.Properties

open import Rome.Terms
open import Rome.Terms.GVars
open import Rome.Semantics.Reduction

open import Rome.Metatheory.Canonicity


--------------------------------------------------------------------------------
-- Getting an applicand out of evidence that (l , φτ) ∈ φ $ xs 
-- (for use in ana)

getApplicand : {l : Label} 
               {φ : NormalType Δ (κ₁ `→ κ₂)} 
               {φτ : NormalType Δ κ₂} 
               {xs : RowLiteral (NormalType Δ κ₁)} → 
               (l , φτ) ∈ (map (map₂ (φ ·′_)) xs) → 
               ∃[ τ ] ((l , τ) ∈ xs × φτ ≡ φ ·′ τ)
getApplicand {xs = []} ()
getApplicand {xs = ((l , τ) ∷ xs)} (here refl) = τ , ((here refl) , refl)
getApplicand {l = l} {φ} {φτ} {xs = (_ ∷ xs)} (there i) with getApplicand {l = l} {φ} {φτ} {xs} i
... | τ , i' , eq = τ , ((there i') , eq)

--------------------------------------------------------------------------------
-- Proof of progress (Entailments)

data EntProgress {π : Pred (NormalType Δ R[ κ ])} (M : Evidence Γ π) : Set where
  Done : 
         EvidenceValue Γ π M → 
         ----------
         EntProgress M

  StepsTo_via_ : 
          (M' : Evidence Γ π) → (M =⇒ M') → 
          --------------------------------------
          EntProgress M

entProgress : ∀ {π : Pred (NormalType ∅ R[ κ ])} (N : Evidence ∅ π) → EntProgress N
entProgress (n-incl i₁) = Done (n-incl i₁)
entProgress (n-plus i₁ i₂ i₃ dsj) = Done (n-plus i₁ i₂ i₃ dsj)
entProgress n@n-refl with norm-≲ n 
... | xs , ω , ys , ωys , refl , refl = StepsTo (n-incl (λ x i → i)) via δ-refl xs ω
entProgress (M n-⨾ N) with entProgress M | entProgress N
... | Done (n-incl i₁) | Done (n-incl i₂) = StepsTo n-incl (i₁ ○ i₂) via δ-⨾ i₁ i₂
... | Done V | StepsTo N' via N=⇒N' = StepsTo (_n-⨾_ M N') via ξ-⨾₂ N=⇒N' 
... | StepsTo M' via M=⇒M' | Done _ = StepsTo (_n-⨾_ M' N) via ξ-⨾₁ M=⇒M'
... | StepsTo M' via M=⇒M' | StepsTo _ via _ = StepsTo (_n-⨾_ M' N) via ξ-⨾₁ M=⇒M'
entProgress (n-plusL≲ N) with entProgress N 
... | Done (n-plus i₁ i₂ i₃ dsj) = StepsTo n-incl i₁ via δ-plusL≲ i₁ i₂ i₃ dsj
... | StepsTo N' via N=⇒N' = StepsTo n-plusL≲ N' via ξ-plusL≲ N=⇒N'
entProgress (n-plusR≲ N) with entProgress N 
... | Done (n-plus i₁ i₂ i₃ dsj) = StepsTo n-incl i₂ via δ-plusR≲ i₁ i₂ i₃ dsj
... | StepsTo N' via N=⇒N' = StepsTo n-plusR≲ N' via ξ-plusR≲ N=⇒N'
entProgress n@n-emptyR with norm-· n
... | xs , _ , ys , _ , zs , _ , refl , refl , refl = 
  StepsTo _ via δ-emptyR 
entProgress n@n-emptyL with norm-· n 
... | .[] , .tt , xs , _ , xs , _ , refl , refl , refl = 
  StepsTo _ via δ-emptyL
entProgress n@(n-map≲ {F = F} N {x = ρ₁} {y = ρ₂} eq₁ eq₂) with entProgress N
... | StepsTo N' via N=⇒N' = StepsTo n-map≲ {F = F} N' eq₁ eq₂ via ξ-map≲ N N' eq₁ eq₂ N=⇒N'
entProgress (n-map≲ {F = F} N {_} {_} refl refl) | Done (n-incl {xs = xs} {ys = ys} i) = 
  StepsTo n-incl ((⊆-cong _ _ (sym ∘ stability-map F) i)) via δ-map≲ i 
entProgress (n-map· N eq₁ eq₂ eq₃) with entProgress N
entProgress (n-map· {F = F} N refl refl refl) | Done (n-plus i₁ i₂ i₃ dsj) = StepsTo 
  n-plus (⊆-cong _ _ (sym ∘ stability-map F) i₁) 
         (⊆-cong _ _ (sym ∘ stability-map F) i₂) 
         (⊆-cong-or _ _ (sym ∘ stability-map F) i₃) 
         _
  via δ-map· i₁ i₂ i₃ dsj
entProgress (n-map· {F = F} N eq₁ eq₂ eq₃) |
  StepsTo N' via N=⇒N' = StepsTo n-map· {F = F} N' eq₁ eq₂ eq₃ via ξ-map· N N' eq₁ eq₂ eq₃ N=⇒N' 
entProgress (n-complR-inert N) with norm-≲ N 
entProgress (n-complR-inert {nsr = ()} N) | xs , _ , ys , _ , refl , refl
entProgress (n-complR N) with entProgress N 
... | Done (n-incl {xs = xs} {ys = ys} {ωxs = ω} {ωys} i) = 
  StepsTo 
    n-plus 
      i 
      (∖s-mono ys xs) 
      (∖s-mono-orᵣ ys xs {toWitness ωys} i)
      _
  via δ-complR i
... | StepsTo N' via N=⇒N' = StepsTo (n-complR N') via ξ-complR N N' N=⇒N'
entProgress (n-complL-inert N) with norm-≲ N 
entProgress (n-complL-inert {nsr = ()} N) | xs , _ , ys , _ , refl , refl
entProgress (n-complL N) with entProgress N 
... | Done (n-incl {xs = xs} {ys = ys} {ωxs = ω} {ωys} i) = 
  StepsTo 
    n-plus 
      (∖s-mono ys xs) 
      i 
      (∖s-mono-orₗ ys xs {toWitness ωys} i)
      _ via δ-complL i
... | StepsTo N' via N=⇒N' = StepsTo (n-complL N') via ξ-complL N N' N=⇒N'
entProgress (cast refl N) = StepsTo N via (δ-cast N)

--------------------------------------------------------------------------------
-- Proof of progress (Terms)

data Progress (M : Term Γ τ) : Set where
  Done : 
         Value M → 
         ----------
         Progress M

  StepsTo_via_ : 
          (M' : Term Γ τ) → (M —→ M') → 
          --------------------------------------
          Progress M

data RecordProgress {xs : RowLiteral (NormalType Δ ★)} (r : Record Γ xs) : Set where
  Done : 
         RecordValue Γ xs r → 
         ----------
         RecordProgress r

  StepsTo_via_ : ∀ 
                   (r' : Record Γ xs) → (r —→ᵣ r') → 
                 --------------------------------------
                 RecordProgress r

--------------------------------------------------------------------------------
-- StatemEvidence of progress for terms and records
       
progress : ∀ (M : Term ∅ τ) → Progress M
recordProgress : ∀ {xs : RowLiteral (NormalType ∅ ★)} → 
                   (M : Record ∅ xs) → RecordProgress M 

--------------------------------------------------------------------------------
-- Proof of record progress

recordProgress ∅ = Done ∅
recordProgress (_▹_⨾_ {xs = xs} l M r) with progress M | recordProgress r 
... | Done V | Done rV = Done (l ▹ V ⨾ rV)
... | StepsTo M' via M—→M' | Done x₂ = StepsTo (l ▹ M' ⨾ r) via ξ-record₂ M—→M'
... | Done V | StepsTo r' via r—→r' = StepsTo l ▹ M ⨾ r' via ξ-record₁ r—→r'
... | StepsTo M' via x₁ | StepsTo r' via x₂ = StepsTo l ▹ M ⨾ r' via ξ-record₁ x₂

--------------------------------------------------------------------------------
-- Proof of Term progress 

------------------------------------------------------------
-- Progress: term-in-term abstraction and application

progress (`λ M) = Done (V-λ M)
progress (M₁ · M₂) with progress M₁ | progress M₂  
progress (M₁ · M₂) | StepsTo M₃ via M₁→M₃ | _ = StepsTo (M₃ · M₂) via (ξ-·1 M₁→M₃)
progress (M₁ · M₂) | _ | StepsTo M₂' via M₂—→M₂' = 
  StepsTo M₁ · M₂' via ξ-·2 M₂—→M₂' 
progress (M₁ · M₂) | Done (V-λ M) | _ = StepsTo (M β[ M₂ ]) via β-λ
progress (M₁ · M₂) | Done (V-▿ {e = e} F G vF vG) | Done (V-Σ {τ = τ} l {M} vM i) with entProgress e 
... | StepsTo e' via e=⇒e' = StepsTo (F ▿ G) e' · (⟨ l ▹ M ⟩via i) via
                               ξ-·1 (ξ-▿₃ F G e e' e=⇒e')
... | Done (n-plus {xs = xs} {ys} {zs} i₁ i₂ i₃ dsj) with i₃ (l , τ) i 
... | left inxs  = StepsTo (F · (⟨ l ▹ M ⟩via inxs)) via δ-▿₁  F G M i₁ i₂ i₃ dsj i inxs
... | right inys = StepsTo (G · (⟨ l ▹ M ⟩via inys)) via δ-▿₂  F G M i₁ i₂ i₃ dsj i inys 
progress (M₁ · M₂) | Done (V-ana ρ φ t M VM) | Done V with 
      row-canonicity-∅ ρ
progress (M₁ · M₂) | Done (V-ana ρ φ τ M VM) | Done (V-Σ {τ = φυ} l {M = N} V i) | xs , ω , refl 
 with getApplicand {φ = φ} (tr ((l , φυ) ∈_) (stability-map φ xs ⁻¹) i) 
... | (υ , i′ , e) = 
  StepsTo _ via  
  δ-ana φ τ υ φυ e M l N V (n-incl (∈→⊆ i′)) i    

------------------------------------------------------------
-- Progress: type-in-term abstraction / application

progress (Λ M) = Done (V-Λ M)
progress (M ·[ τ ]) with progress M 
... | Done (V-Λ M₁) = StepsTo (M₁ β·[ τ ]) via β-Λ
... | StepsTo M' via M→M' = StepsTo (M' ·[ τ ]) via (ξ-·[] M→M')

----------------------------------------
-- Progress: recursive terms

progress (In F M) with progress M 
... | Done V = Done (V-In F V)
... | StepsTo M' via M→M' = StepsTo (In F M') via (ξ-In M→M')
progress (Out F M) with progress M 
... | Done (V-In .F {M'} V) = StepsTo M' via δ-μ
... | StepsTo M' via M→M' = StepsTo (Out F M') via (ξ-Out M→M')
progress (fix M) = StepsTo M · (fix M) via (δ-fix M)

------------------------------------------------------------
-- Progress: evidence abstraction/application

progress (`ƛ M) = Done (V-ƛ M)
progress (M ·⟨ n ⟩) with progress M
... | Done (V-ƛ M') = StepsTo (M' βπ[ n ]) via β-ƛ
... | StepsTo M' via M→M' = StepsTo M' ·⟨ n ⟩ via ξ-·⟨⟩ M→M'

------------------------------------------------------------
-- Progress: label literals 

progress (# ℓ) = Done V-#

------------------------------------------------------------
-- Progress: record primitives

progress (_Π▹ne_ {l = l} M M₁) = ⊥-elim (noNeutrals l)
progress (M Π▹ N) with progress M 
... | Done (V-# {l = lab l}) = StepsTo ⟨ l ▹ N ⨾ ∅ ⟩ via δ-Π▹ N
... | StepsTo M' via M→M' = StepsTo (M' Π▹ N) via ξ-Π▹₁ N M M' M→M'
progress (_Π/ne_ {l = l} M M₁) = ⊥-elim (noNeutrals l)
progress (M Π/ ℓ) with progress M 
... | Done (V-Π (_ ▹ M' ⨾ ∅) (_ ▹ V ⨾ ∅)) = StepsTo M' via δ-Π/ M' ℓ 
... | StepsTo M' via M→M' = StepsTo M' Π/ ℓ via ξ-Π/₁ M M' ℓ M→M'
progress (prj M n) with progress M | entProgress n | norm-≲ n
... | StepsTo M' via M→M' | _ | _ = StepsTo prj M' n via ξ-prj M M' n M→M'
... | _ | StepsTo n' via n=⇒n' | _ = StepsTo (prj M n') via ξ-prj⇒ M n n' n=⇒n'
progress (prj M n) | Done (V-Π r rV) | Done (n-incl {xs = xs} {ωxs = ω} {ωys} i) | _ = 
  StepsTo ⟨ project r i ⟩ via (δ-prj r i)
progress ((M₁ ⊹ M₂) n) with progress M₁ | progress M₂ | entProgress n 
... | StepsTo M₁' via M₁—→M₁' | _ | _ = StepsTo (M₁' ⊹ M₂) n via ξ-⊹₁ M₁ M₁' M₂ n M₁—→M₁'
... | _ | StepsTo M₂' via M₂—→M₂' | _ = StepsTo (M₁ ⊹ M₂') n via ξ-⊹₂ M₁ M₂ M₂' n M₂—→M₂' 
... | _ | _ | StepsTo n' via n=⇒n' = StepsTo (M₁ ⊹ M₂) n' via ξ-⊹₃ M₁ M₂ n n' n=⇒n'
... | Done (V-Π {xs} r₁ Vr₁) | Done (V-Π {ys} r₂ Vr₂) | Done (n-plus i₁ i₂ i₃ dsj) = 
  StepsTo ⟨ (r₁ ⊹⊹ r₂) i₃ ⟩ via δ-⊹ r₁ r₂ i₁ i₂ i₃ dsj
progress (syn ρ φ M) with progress M | row-canonicity-∅ ρ
... | Done V | xs , ω , refl = StepsTo _ via δ-syn φ xs {ω} M
... | StepsTo M' via M—→M' | _ = StepsTo syn ρ φ M' via ξ-Syn ρ φ M M' M—→M'

------------------------------------------------------------
-- Progress: variant primitives

progress (_Σ▹ne_ {l = l} M M₁) = ⊥-elim (noNeutrals l)
progress (M Σ▹ N) with progress M 
... | Done (V-# {l = lab l}) = StepsTo (⟨ l ▹ N ⟩via (here refl)) via δ-Σ▹ N
... | StepsTo M' via M→M' = StepsTo (M' Σ▹ N) via ξ-Σ▹₁ N M M' M→M'
progress (_Σ/ne_ {l = l} M M₁) = ⊥-elim (noNeutrals l)
progress (M Σ/ ℓ) with progress M 
... | Done (V-Σ l {M'} V (here refl)) = StepsTo M' via (δ-Σ/ M' ℓ)
... | StepsTo M' via M→M' = StepsTo M' Σ/ ℓ via ξ-Σ/₁ M M' ℓ M→M'
progress (inj M n) with progress M | entProgress n 
... | StepsTo M' via M—→M' | _  = StepsTo (inj M' n) via (ξ-inj M M' n M—→M')
... | Done V  | StepsTo n' via n—→n'  = StepsTo inj M n' via ξ-inj⇒ M n n' n—→n'
... | Done (V-Σ l {M'} V i) | Done (n-incl i₁) = StepsTo (⟨ l ▹ M' ⟩via i₁ (l , _) i) via δ-inj l M' i₁ i
progress ((M₁ ▿ M₂) n) with progress M₁ | progress M₂ | entProgress n 
... | StepsTo M₁' via M₁—→M₁' | _ | _ = StepsTo (M₁' ▿ M₂) n via ξ-▿₁ M₁ M₁' M₂ n M₁—→M₁'
... | _ | StepsTo M₂' via M₂—→M₂' | _ = StepsTo (M₁ ▿ M₂') n via ξ-▿₂ M₁ M₂ M₂' n M₂—→M₂'
... | _ | _ | StepsTo n' via n=⇒n' = StepsTo (M₁ ▿ M₂) n' via ξ-▿₃ M₁ M₂ n n' n=⇒n'
... | Done V₁ | Done V₂ | Done Vn = Done (V-▿ M₁ M₂ V₁ V₂)
progress ⟨ r ⟩ with recordProgress r 
... | Done V = Done (V-Π r V)
... | StepsTo r' via r—→r' = StepsTo ⟨ r' ⟩ via ξ-⟨⟩ r—→r'
progress (⟨_▹_⟩via_ {xs = xs} {ω} l M i) with progress M 
... | Done V = Done (V-Σ l V i)
... | StepsTo M' via M→M' = StepsTo (⟨ l ▹ M' ⟩via i) via ξ-Σ M M' i M→M'
progress (ana ρ φ τ M) with progress M 
... | Done V = Done (V-ana ρ φ τ M V)
... | StepsTo M' via M—→M' = StepsTo ana ρ φ τ M' via ξ-Ana ρ φ τ M M' M—→M'

------------------------------------------------------------
-- Progress: type casts

progress (cast refl M) = StepsTo M via δ-cast M 
