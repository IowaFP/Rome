-- #TODO[Add safe flag back once holes are filled]
-- {-# OPTIONS --safe #-}

module ROmega.Terms.GVars where

open import ROmega.Kinds.Syntax
open import ROmega.Kinds.GVars public
open import ROmega.Terms.Syntax
open import ROmega.NormalTypes.Syntax

variable
  Γ Γ₁ Γ₂ Γ₃ : Env Δ ιΓ
  τ τ' υ υ' τ₁ τ₂ υ₁ υ₂  : NormalType Δ ★
  l l₁ l₂    : NormalType Δ L
  ρ ρ₁ ρ₂ ρ₃ : NormalType Δ R[ κ ]
  π π₁ π₂ π₃ : NormalPred Δ R[ κ ]
