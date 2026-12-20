{-# OPTIONS --safe #-}

module Rome.NormalTypes.Properties.Normality where

open import Rome.Prelude
open import Rome.Prelude.Equivalence hiding (_↪_)
open import Rome.Kinds.Syntax
open import Rome.Kinds.GVars
open import Rome.Types.Syntax
open import Rome.NormalTypes.Syntax

--------------------------------------------------------------------------------
-- Normality as a predicate

IsNormal : (τ : Type Δ κ) → Set
IsNormal {Δ = Δ} {κ = κ} τ = Σ[ τ′ ∈ (NormalType Δ κ) ] (τ ≡ ⇑ τ′)

NormalForms : KEnv → Kind → Set
NormalForms Δ κ = Σ[ τ ∈ (Type Δ κ) ] (IsNormal τ)

-- Types are a subtype of NormalType:
-- NormalType Δ κ is isomorphic to just the set of Types τ
-- that satisfy IsNormal τ
Normal-≃ : NormalType Δ κ ≃ NormalForms Δ κ 
Normal-≃ = 
    f , (has-inverse⇒is-equiv (Inv f⁻¹ ρ σ)) 
  where
    f : NormalType Δ κ → NormalForms Δ κ
    f τ = ⇑ τ , (τ , refl) 
    f⁻¹ : NormalForms Δ κ → NormalType Δ κ 
    f⁻¹ (τ , τ′ , e) = τ′

    σ : f {Δ = Δ} {κ = κ} ∘ f⁻¹ ∼ id 
    σ (τ , τ′ , refl) = refl 

    ρ : f⁻¹ {Δ = Δ} {κ = κ} ∘ f ∼ id 
    ρ = refl-∼