{-# OPTIONS --allow-unsolved-metas #-}
module Rome.NormalTypes.SynAna where

open import Rome.Prelude
open import Rome.Kinds.Syntax
open import Rome.Kinds.GVars

open import Rome.Types.Syntax
open import Rome.Types.Substitution
open import Rome.Types.Renaming
open import Rome.Types.Equivalence

open import Rome.NormalTypes.Syntax
open import Rome.NormalTypes.Renaming
open import Rome.NormalTypes.Substitution
open import Rome.NormalTypes.Properties.Renaming
open import Rome.NormalTypes.Properties.Substitution

open import Rome.Metatheory.Stability

open import Rome.NbE.Renaming
open import Rome.NbE.Syntax

open import Rome.Metatheory.Soundness

open import Rome.Types.Properties.Renaming
open import Rome.Types.Properties.Equivalence
open import Rome.Types.Properties.Substitution

open import Rome.NbE.Normalization

--------------------------------------------------------------------------------
-- Some type equalities occur in both ana and syn, so we generalize
-- to lemmas

module _ where 
  open ≡-Reasoning

  sub-K²φ·′η-norm-Z : (φ : NormalType Δ₁ (κ `→ ★))
                      (l : Label) → 
                       ⟦ ((⇑ (weakenₜNF (weakenₜNF φ) ·′ η-norm (` Z)))
                          [ liftsₜ (⇑ ∘ extendₜNF {κ = L} idSubst (lab l)) ]ₛ) ⟧
                      (lifte idEnv)
                      ≡ weakenₜNF φ ·′ η-norm (` Z)
  sub-K²φ·′η-norm-Z φ l = begin 
    
      ⟦ (⇑ (weakenₜNF (weakenₜNF φ) ·′ η-norm (` Z)))
        [ liftsₜ (⇑ ∘ extendₜNF {κ = L} idSubst (lab l)) ]ₛ ⟧ (lifte idEnv)
      ≡⟨ ↻-lifted-subₜNF-eval (extendₜNF idSubst (lab l)) (weakenₜNF (weakenₜNF φ) ·′ η-norm (` Z)) ⁻¹  ⟩ 
    ((weakenₜNF (weakenₜNF φ) ·′ η-norm (` Z)) [ liftsₜNF (extendₜNF {κ = L} idSubst (lab l)) ]ₛ) 
      ≡⟨ ↻-subₜNF-·′ (liftsₜNF (extendₜNF idSubst (lab l))) (weakenₜNF (weakenₜNF φ)) (η-norm (` Z))  ⟩ 
       (((weakenₜNF (weakenₜNF φ)) [ liftsₜNF (extendₜNF {κ = L} idSubst (lab l)) ]ₛ) 
       ·′ (η-norm (` Z) [ liftsₜNF (extendₜNF {κ = L} idSubst (lab l)) ]ₛ)) 
      ≡⟨ ap₂ _·′_
          {x =
           weakenₜNF (weakenₜNF φ) [ liftsₜNF (extendₜNF {κ = L} idSubst (lab l)) ]ₛ}
          {weakenₜNF φ}
          {η-norm (` Z) [ liftsₜNF (extendₜNF {κ = L} idSubst (lab l)) ]ₛ}
          {η-norm (` Z) [ liftsₜNF (extendₜNF {κ = L} idSubst (lab l)) ]ₛ}
          (liftsₜ-extendₜNF-weakenₜNF-cancel (lab l) φ) refl ⟩ 
    (weakenₜNF φ ·′ (η-norm (` Z) [ liftsₜNF (extendₜNF {κ = L} idSubst (lab l)) ]ₛ)) 
      ≡⟨ ap₂ _·′_
          {x = weakenₜNF φ}
          {weakenₜNF φ}
          {η-norm (` Z) [ liftsₜNF (extendₜNF {κ = L} idSubst (lab l)) ]ₛ}
          {η-norm (` Z)}
          refl (↻-subₜNF-η-norm  (liftsₜNF (extendₜNF idSubst (lab l))) Z ) ⟩ 
    (weakenₜNF φ ·′ (η-norm (` Z))) ∎


  sub-φ·′υ-β : (φ : NormalType Δ₁ (κ `→ ★))
             (υ : NormalType Δ₁ κ) → 
             (weakenₜNF φ ·′ η-norm (` Z)) βₜNF[ υ ]
            ≡ φ ·′ υ
  sub-φ·′υ-β φ υ = begin 
    (weakenₜNF φ ·′ η-norm (` Z)) [ extendₜNF idSubst υ ]ₛ  
      ≡⟨ ↻-subₜNF-·′ (extendₜNF idSubst υ) (weakenₜNF φ) (η-norm (` Z)) ⟩ 
    ((weakenₜNF φ) [ extendₜNF idSubst υ ]ₛ) ·′ ((η-norm (` Z)) [ extendₜNF idSubst υ ]ₛ)   
      ≡⟨ ap₂ _·′_ (extendₜNF-weakenₜNF-cancel idSubst φ {υ}) refl  ⟩ 
    (φ [ idSubst ]ₛ) ·′ ((η-norm (` Z)) [ extendₜNF idSubst υ ]ₛ)   
      ≡⟨ ap₂ _·′_ (subₜNF-id φ) refl ⟩ 
    φ ·′ ((η-norm (` Z)) [ extendₜNF idSubst υ ]ₛ)   
      ≡⟨ ap₂ _·′_ 
             {x = φ} {φ} 
             {(η-norm (` Z)) [ extendₜNF idSubst υ ]ₛ} {υ} 
             refl (↻-subₜNF-η-norm (extendₜNF idSubst υ) Z) ⟩ 
    φ ·′ υ ∎

  doublelifts-·′ : {κ₁ κ₂ : Kind}
                   (σ : SubstitutionₜNF Δ₁ Δ₂) 
                   (φ : NormalType Δ₁ (κ₂ `→ ★)) → 
                        ⟦ subₜ (liftsₜ {κ = κ₂} (liftsₜ {κ = κ₁} (⇑ ∘ σ))) 
                            (⇑ (weakenₜNF (weakenₜNF φ) ·′ (η-norm (` Z)))) ⟧
                          (lifte (lifte idEnv)) 
                    ≡ weakenₜNF (weakenₜNF (φ [ σ ]ₛ)) ·′ η-norm (` Z)
  doublelifts-·′ {κ₁ = κ₁} {κ₂} σ φ = begin
    ⟦ (subₜ (liftsₜ {κ = κ₂} (liftsₜ {κ = κ₁} (⇑ ∘ σ))) 
        (⇑ (weakenₜNF (weakenₜNF φ) ·′ (η-norm (` Z))))) ⟧  
      (lifte (lifte idEnv)) 
      ≡⟨ ↻-lifted²-subₜNF-eval σ (weakenₜNF (weakenₜNF φ) ·′ η-norm (` Z)) ⁻¹ ⟩ 
    ((weakenₜNF (weakenₜNF φ) ·′ η-norm (` Z)) [ liftsₜNF (liftsₜNF σ) ]ₛ)
      ≡⟨ ↻-subₜNF-·′ (liftsₜNF (liftsₜNF σ)) (weakenₜNF (weakenₜNF φ)) (η-norm (` Z)) ⟩
    (((weakenₜNF (weakenₜNF φ) [ liftsₜNF (liftsₜNF σ) ]ₛ) ·′ (η-norm (` Z) [ liftsₜNF (liftsₜNF σ) ]ₛ)))
      ≡⟨ ap₂ _·′_ 
          (↻-liftsₜNF-weakenₜNF (liftsₜNF σ) (weakenₜNF φ) ○ ap weakenₜNF (↻-liftsₜNF-weakenₜNF σ φ)) 
          (↻-subₜNF-η-norm (liftsₜNF (liftsₜNF σ)) Z)  ⟩ 
    (weakenₜNF (weakenₜNF (φ [ σ ]ₛ)) ·′ η-norm (` Z)) ∎


--------------------------------------------------------------------------------
-- renaming and substitution congruence for Syn

module _ {Δ : KEnv ιΔ} 
         {κ : Kind ικ}
         (φ : NormalType Δ (κ `→ ★))
         (ρ : NormalType Δ R[ κ ])
         (τ : NormalType Δ (★ {ι})) where 

  -- We define the body separately so that we can name the theorems equating it.
  AnaBody₀ : NormalType ((Δ , L) , κ) ★
  AnaBody₀ = 
    ((` (S Z) ▹ⁿ η-norm (` Z)) ≲ (weakenₜNF (weakenₜNF ρ))) ⇒ 
    # (ne (` (S Z))) `→  
    weakenₜNF (weakenₜNF φ) ·′ η-norm (` Z) `→ 
    weakenₜNF (weakenₜNF τ)

  -- And we also define its intermediary shape
  AnaBody₁ : NormalType Δ (L) → 
              NormalType (Δ , κ) ★
  AnaBody₁ l =  
    ((weakenₜNF l ▷ η-norm (` Z)) ≲ weakenₜNF ρ) ⇒ 
    # (weakenₜNF l) `→ 
    weakenₜNF φ ·′ η-norm (` Z) `→ 
    weakenₜNF τ

  -- And its final shape
  AnaBody₂ : NormalType Δ (L) → 
            NormalType Δ κ → 
            NormalType Δ ★
  AnaBody₂ ℓ υ = 
    ((ℓ ▷ υ) ≲ ρ) ⇒  # ℓ `→ φ ·′ υ `→ τ

  -- With quantifiers
  AnaNF : NormalType Δ ★
  AnaNF = 
    `∀ {κ = L} 
      (`∀ {κ = κ} AnaBody₀)
 
------------------------------------------------------------------------------
-- renaming and substitution congruence for Ana

module _ {Δ₁ : KEnv ιΔ₁}  
         {κ : Kind ικ}
         (φ : NormalType Δ₁ (κ `→ ★))
         (ρ : NormalType Δ₁ R[ κ ])
         (τ : NormalType Δ₁ (★ {ι})) where   

  renₜNF-AnaNF : (r : Renaming Δ₁ Δ₂) → 
                    renₜNF r (AnaNF φ ρ τ) 
                  ≡ AnaNF (renₜNF r φ) (renₜNF r ρ) (renₜNF r τ)
  renₜNF-AnaNF r = 
    ap 
    `∀ (ap 
      `∀ (((refl ▹ⁿₐₚ (↻-renₜNF-η-norm (liftₜ (liftₜ r)) (` Z))) 
           ≲ₐₚ (↻-weakenₜNF-liftₜ²-renₜNF ρ r)) ⇒ₐₚ
        (refl →ₐₚ
          ((  ↻-renₜNF-·′ (liftₜ (liftₜ r)) (weakenₜNF (weakenₜNF φ)) (η-norm (` Z)) 
            ○ ap₂ _·′_  
                 (↻-weakenₜNF-liftₜ²-renₜNF φ r) 
                (↻-renₜNF-η-norm (liftₜ (liftₜ r)) (` Z))) 
            →ₐₚ (↻-weakenₜNF-liftₜ²-renₜNF τ r)))))
  
  subₜNF-AnaNF : (σ : SubstitutionₜNF Δ₁ Δ₂) → 
                    (AnaNF φ ρ τ) [ σ ]ₛ
                  ≡ AnaNF (φ [ σ ]ₛ) (ρ [ σ ]ₛ) (τ [ σ ]ₛ)
  subₜNF-AnaNF σ = 
    ap 
    `∀ (ap 
      `∀ (ap₂ _⇒_ 
        (ap₂ _≲_ 
          (ap (` (S Z) ▹ⁿ_) 
              (weaken-⇓² (subₜ (liftsₜ (liftsₜ (⇑ ∘ σ))) (⇑ (η-norm (` Z))))  
            ○ ↻-subₜ-η-norm (liftsₜ (liftsₜ (⇑ ∘ σ))) Z )) 
          (doublelifts σ ρ)) 
        (ap₂ _`→_ 
          refl 
          (ap₂ _`→_ 
               (doublelifts-·′ σ φ)
              -- ( weaken-⇓² (subₜ (liftsₜ (liftsₜ (⇑ ∘ σ))) (⇑ (weakenₜNF (weakenₜNF φ) ·′ η-norm (` Z)))) 
              -- ○ {!↻-subₜNF-·′ (liftsₜNF (liftsₜNF σ)) (weakenₜNF (weakenₜNF φ)) (η-norm (` Z)) !}) -- {!soundness (↻-·′-⇑ (weakenₜNF (weakenₜNF φ)) (η-norm (` Z)))!}  ) 
                -- ap (⇓ ∘ subₜ (liftsₜ (liftsₜ (⇑ ∘ σ))))
              (doublelifts σ τ)))))

  -- Substitution of (lab l) of (AnaBody₀ ρ τ) has no effect.
  AnaBody·[_] : (l : String) → 
                  eval
                  (subₜ (liftsₜ (⇑ ∘ (extendₜNF idSubst (lab l))))
                    (⇑ (AnaBody₀ φ ρ τ)))
                  (lifte idEnv)
                  ≡ AnaBody₁ φ ρ τ (lab l)
  AnaBody·[ l ] = 
    (ap₂ _⇒_ 
      (ap₂ _≲_ 
        (cong-⦅⦆ (cong (_∷ []) (cong (l ,_) 
        (  weaken-⇓ (⇑ (η-norm (` Z)) [ liftsₜ (⇑ ∘ extendₜNF idSubst (lab l)) ]ₛ) 
        ○ ↻-subₜ-η-norm (liftsₜ (⇑ ∘ extendₜNF idSubst (lab l))) Z ))))
        ( ↻-lifted-subₜNF-eval (extendₜNF idSubst (lab l)) (weakenₜNF (weakenₜNF ρ)) ⁻¹ 
        ○ liftsₜ-extendₜNF-weakenₜNF-cancel (lab l) ρ)))
      (ap₂ _`→_ 
        (ap # refl)
         (ap₂ _`→_ 
           (sub-K²φ·′η-norm-Z φ l) 
           ( ↻-lifted-subₜNF-eval (extendₜNF idSubst (lab l)) (weakenₜNF (weakenₜNF τ)) ⁻¹ 
           ○ liftsₜ-extendₜNF-weakenₜNF-cancel (lab l) τ)))

  -- Likewise, substitution of Υ over AnaBody₁ ρ τ (lab l)
  AnaBody·[_]·[_] : (l : String)
                    (υ : NormalType Δ₁ κ) → 
                    (AnaBody₁ φ ρ τ (lab l)) βₜNF[ υ ] 
                  ≡ AnaBody₂ φ ρ τ (lab l) υ
  AnaBody·[ l ]·[ υ ] = 
    (ap₂ _⇒_ 
      (ap₂ _≲_ 
        (cong-⦅⦆ (cong (_∷ []) (cong (l ,_) 
          ( ↻-subₜ-η-norm (⇑ ∘ extendₜNF idSubst υ) Z
          ○ stability υ))))
          -- This property is needed semantically in ana's semantic soundness
          -- proof.
          (extendₜNF-weakenₜNF-cancel idSubst ρ {υ} 
        ○ subₜNF-id ρ)) 
      (ap₂ _`→_ 
        (ap # refl)
         (ap₂ _`→_ 
           (sub-φ·′υ-β φ υ) 
           (extendₜNF-weakenₜNF-cancel idSubst τ {υ}
           ○ subₜNF-id τ)))) 
  

  -- We prove this in two steps:
  -- 1. Substituting (lab l) into AnaBody₀ ρ τ is AnaBody₁ ρ τ (lab l)
  -- 2. Substitution υ into AnaBody₁ ρ τ (lab l) is AnaBody₂ ρ τ (lab l) υ.
  saturate-ana : (l : String) → 
                 (υ : NormalType Δ₁ κ) → 
                 (eval 
                    (subₜ (liftsₜ (⇑ ∘ (extendₜNF idSubst (lab l)))) 
                      (⇑ (AnaBody₀ φ ρ τ))) 
                    (lifte idEnv)) βₜNF[ υ ]
                 ≡ AnaBody₂ φ ρ τ (lab l) υ 

  saturate-ana  l υ = 
      ap (_βₜNF[ υ ])  (AnaBody·[ l ]) 
    ○ AnaBody·[ l ]·[ υ ]

--------------------------------------------------------------------------------
-- Synthesis bodies

module _ {Δ : KEnv ιΔ} 
         {κ : Kind ικ}
         (φ : NormalType Δ (κ `→ ★ {ι}))
         (ρ : NormalType Δ R[ κ ]) where 

  -- We define the body separately so that we can name the theorems equating it.
  SynBody₀ : NormalType ((Δ , L) , κ) ★
  SynBody₀ = 
    ((` (S Z) ▹ⁿ η-norm (` Z)) ≲ (weakenₜNF (weakenₜNF ρ))) ⇒ 
    (# (ne (` (S Z))) `→ 
    (weakenₜNF (weakenₜNF φ) ·′ (η-norm (` Z))))

  -- And we also define its intermediary shape
  SynBody₁ : NormalType Δ (L) → 
              NormalType (Δ , κ) ★
  SynBody₁ l =  
    ((weakenₜNF l ▷ η-norm (` Z)) ≲ (weakenₜNF ρ)) ⇒ 
    # (weakenₜNF l) `→ 
    weakenₜNF φ ·′ η-norm (` Z)

--   -- And its final shape
  SynBody₂ : NormalType Δ (L) → 
            NormalType Δ κ → 
            NormalType Δ ★
  SynBody₂ ℓ υ = 
    ((ℓ ▷ υ) ≲ ρ) ⇒ # ℓ `→ φ ·′ υ

--   -- With quantifiers
  SynNF : NormalType Δ ★
  SynNF = 
    `∀ {κ = L} 
      (`∀ {κ = κ} SynBody₀)
 
--------------------------------------------------------------------------------
-- renaming and substitution congruence for Syn

module _ {Δ₁ : KEnv ιΔ} 
         {κ : Kind ικ}
         (φ : NormalType Δ₁ (κ `→ ★ {ι}))
         (ρ : NormalType Δ₁ R[ κ ]) where   

  ----------------------------------------
  -- Renaming congruence

  renₜNF-SynNF : (r : Renamingₜ Δ₁ Δ₂) → 
                    renₜNF r (SynNF φ ρ) 
                  ≡ SynNF (renₜNF r φ) (renₜNF r ρ)
  renₜNF-SynNF r = 
    ap 
    `∀ (ap 
      `∀ (ap₂ _⇒_ 
        (ap₂ _≲_ 
          (ap (` (S Z) ▹ⁿ_) (↻-renₜNF-η-norm (liftₜ (liftₜ r)) (` Z))) 
          (↻-weakenₜNF-liftₜ²-renₜNF ρ r))
        (ap₂ _`→_ 
          refl 
            (↻-renₜNF-·′ (liftₜ (liftₜ r)) (weakenₜNF (weakenₜNF φ)) (η-norm (` Z)) 
          ○ ap₂ _·′_  
               (↻-weakenₜNF-liftₜ²-renₜNF φ r) 
              (↻-renₜNF-η-norm (liftₜ (liftₜ r)) (` Z))))))

  ----------------------------------------
  -- Substitution congruence

  subₜNF-SynNF : (σ : SubstitutionₜNF Δ₁ Δ₂) → 
                    (SynNF φ ρ) [ σ ]ₛ
                  ≡ SynNF (φ [ σ ]ₛ) (ρ [ σ ]ₛ)
  subₜNF-SynNF σ = 
    ap 
    `∀ (ap 
      `∀ (ap₂ _⇒_ 
        (ap₂ _≲_ 
          (ap (` (S Z) ▹ⁿ_) 
              (weaken-⇓² (subₜ (liftsₜ (liftsₜ (⇑ ∘ σ))) (⇑ (η-norm (` Z))))  
            ○ ↻-subₜ-η-norm (liftsₜ (liftsₜ (⇑ ∘ σ))) Z )) 
          (doublelifts σ ρ)) 
        (ap₂ _`→_ 
          refl 
          (doublelifts-·′ σ φ))))
          -- 1. Abstract this to a lemma
          -- 2. Should try to turn liftsₜ into liftsₜNF first with some doubly lifted version of
          --    ↻-lifted-subₜNF-eval...
          --    Or, actually, this is 100% just doublelifts over the application (K² φ ·′ υ). 
          --    I imagine I can tweak or generalize the doublelifts logic to get this result.
          -- {! (doublelifts-·′ σ φ) !})))

  ----------------------------------------
  -- syn saturation: Turning SynBody (⇑ φ) (υ ρ) applied to (lab l) 
  -- and υ into SynBody₂ φ ρ (lab l) υ.

  -- Substitution of (lab l) of (SynBody ρ τ) has no effect.
  SynBody·[_] : (l : String) → 
                  eval
                  (subₜ (liftsₜ (⇑ ∘ (extendₜNF idSubst (lab l))))
                    (⇑ (SynBody₀ φ ρ)))
                  (lifte idEnv)
                  ≡ SynBody₁ φ ρ (lab l)
  SynBody·[ l ] = 
    (ap₂ _⇒_ 
      (ap₂ _≲_ 
        (cong-⦅⦆ (cong (_∷ []) (cong (l ,_) 
        ( weaken-⇓ ((⇑ (η-norm (` Z))) [ liftsₜ (⇑ ∘ extendₜNF idSubst (lab l)) ]ₛ) 
        ○ ↻-subₜ-η-norm (liftsₜ (⇑ ∘ extendₜNF idSubst (lab l))) Z))))
        ( ↻-lifted-subₜNF-eval (extendₜNF idSubst (lab l)) (weakenₜNF (weakenₜNF ρ)) ⁻¹ 
        ○ liftsₜ-extendₜNF-weakenₜNF-cancel (lab l) ρ))
      (ap (_ `→_) (sub-K²φ·′η-norm-Z φ l))) 

  -- Likewise, substitution of Υ over SynBody₁ ρ τ (lab l)
  SynBody·[_]·[_] : (l : String)
                  (υ : NormalType Δ₁ κ) → 
                    (SynBody₁ φ ρ (lab l)) βₜNF[ υ ] 
                  ≡ SynBody₂ φ ρ (lab l) υ
  SynBody·[ l ]·[ υ ] = 
    (ap₂ _⇒_ 
      (ap₂ _≲_ 
        (cong-⦅⦆ (cong (_∷ []) (cong (l ,_) 
          ( ↻-subₜ-η-norm (⇑ ∘ extendₜNF idSubst υ) Z 
          ○ stability υ))))
          (extendₜNF-weakenₜNF-cancel idSubst ρ {υ} 
        ○ subₜNF-id ρ)) 
      (ap₂ _`→_ 
        (ap # refl)
         (sub-φ·′υ-β φ υ)))  -- (stability υ)
  
  -- We prove this in two steps:
  -- 1. Substituting (lab l) into SynBody ρ τ is SynBody₁ ρ τ (lab l)
  -- 2. Substitution υ into SynBody₁ ρ τ (lab l) is SynBody₂ ρ τ (lab l) υ.
  saturate-Syn : (l : String) → 
                 (υ : NormalType Δ₁ κ) → 
                 (eval 
                    (subₜ (liftsₜ (⇑ ∘ (extendₜNF idSubst (lab l)))) 
                      (⇑ (SynBody₀ φ ρ))) 
                    (lifte idEnv)) βₜNF[ υ ]
                 ≡ SynBody₂ φ ρ (lab l) υ 

  saturate-Syn  l υ = 
      ap (_βₜNF[ υ ]) (SynBody·[ l ]) 
    ○ SynBody·[ l ]·[ υ ]
