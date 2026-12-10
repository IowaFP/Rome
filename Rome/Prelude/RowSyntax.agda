{-# OPTIONS --safe #-}
-- {-# OPTIONS --safe #-}
module Rome.Prelude.RowSyntax where

open import Rome.Prelude.Base

--------------------------------------------------------------------------------
-- Minimal row syntax
--
-- We have different representations of rows, e.g. lists:
--   RowLiteral = List (Label × A) 
-- and finite maps:
--  Row A = Σ[ n ] (Fin n → A).
-- A *minimal row theory*, á la Morris & McKinna 2019, permits:
-- - row singletons
-- - the empty row
-- and otherwise employs a predicate system to describe more elaborate 
-- row formation. We'll use a typeclass to capture names for empty
-- rows (ε) and singleton formation (_▷_).


record EmptyRow {ℓ} (M : Set ℓ) : Set ℓ where
  field
    ε    : M

open EmptyRow {{...}} public

record SingletonRow {ℓ₁ ℓ₂ ℓ₃} 
                    (L : Set ℓ₁) 
                    (A : Set ℓ₂) 
                    (M : Set ℓ₂ → Set ℓ₃) : Set (ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃) where
  field
    _▷_ : L → A → M A

open SingletonRow {{...}} public


--------------------------------------------------------------------------------
-- Simple row syntax
--
-- A *simple row* is a minimal row that additionally supports extension.


record SimpleRow {ℓ₁ ℓ₂ ℓ₃ ℓ₄} 
                 (L : Set ℓ₁) (A : Set ℓ₂) (M : Set ℓ₂ → Set ℓ₃)
                 (P : Set ℓ₁ → Set ℓ₂ → Set ℓ₄)  : Set (ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃ ⊔ ℓ₄) where
  field
    _⨾⨾_     : P L A → M A → M A 

open SimpleRow {{...}} public
