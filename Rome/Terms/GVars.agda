-- #TODO[Add safe flag back once holes are filled]
-- {-# OPTIONS --safe #-}

module Rome.Terms.GVars where

open import Rome.Kinds.Syntax
open import Rome.Kinds.GVars public
open import Rome.Terms.Syntax
open import Rome.Types.Syntax
open import Rome.NormalTypes.Syntax

variable
  Γ Γ₁ Γ₂ Γ₃ : Env Δ
  τ τ' υ υ' τ₁ τ₂ υ₁ υ₂  : NormalType Δ ★
  l l₁ l₂    : NormalType Δ L
  ρ ρ₁ ρ₂ ρ₃ : NormalType Δ R[ κ ]
  π π₁ π₂ π₃ : Pred (NormalType Δ R[ κ ])
