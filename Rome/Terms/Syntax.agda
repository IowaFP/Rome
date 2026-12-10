{-# OPTIONS --safe #-}
module Rome.Terms.Syntax where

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
open import Rome.NormalTypes.Properties.Substitution
open import Rome.NbE.Normalization
open import Rome.NormalTypes.SynAna

open import Rome.Metatheory.Soundness
open import Rome.Metatheory.Stability

--------------------------------------------------------------------------------
-- First define Environments mapping Variables to predicates and types

data Env : KEnv → Set where
  ∅ : Env ∅
  _,_  : Env Δ → NormalType Δ ★ → Env Δ
  _,,_ : Env Δ → (κ : Kind) → Env (Δ , κ)
  _,,,_ : Env Δ → Pred (NormalType Δ R[ κ ]) → Env Δ

private
  variable
    Γ Γ₁ Γ₂ Γ₃ : Env Δ
    τ τ₁ τ₂  : NormalType Δ ★
    υ υ₁ υ₂  : NormalType Δ ★
    l l₁ l₂    : NeutralType Δ L
    ρ ρ₁ ρ₂ ρ₃ : NormalType Δ R[ κ ]
    π π₁ π₂ π₃ : Pred (NormalType Δ R[ κ ])

data PVar : Env Δ → Pred (NormalType Δ R[ κ ]) → Set where
  Z : PVar (Γ ,,, π) π
  S : PVar Γ π₁  → PVar (Γ ,,, π₂) π₁
  T : PVar Γ π → PVar (Γ , τ) π 
  K : PVar Γ π → PVar (Γ ,, κ₂) (weakenPredₜNF π) 

data Var : Env Δ → NormalType Δ ★ → Set where
  Z : Var (Γ , τ) τ
  S : Var Γ τ₁  → Var (Γ , τ₂) τ₁
  K : Var Γ τ → Var (Γ ,, κ) (weakenₜNF τ) 
  P : Var Γ τ → Var (Γ ,,, π) τ 

--------------------------------------------------------------------------------
-- EntailmEvidence relation on predicates 
      
data Evidence {Δ : KEnv} (Γ : Env Δ)  : Pred (NormalType Δ R[ κ ]) → Set where 
  n-var : 
        PVar Γ π → 
        -----------
        Evidence Γ π 

  n-incl :  ∀ {xs ys : RowLiteral (NormalType Δ κ)} → 
           {ωxs : True (ordered? xs)} 
           {ωys : True (ordered? ys)} → 

          xs ⊆ ys → 
          --------------------------------------------
          Evidence Γ ((⦅ xs  ⦆ ωxs) ≲ (⦅ ys ⦆ ωys))

  n-plus : ∀ {xs ys zs : RowLiteral (NormalType Δ κ)} → 
           {ωxs : True (ordered? xs)} 
           {ωys : True (ordered? ys)} 
           {ωzs : True (ordered? zs)} → 
          xs ⊆ zs → 
          ys ⊆ zs → 
          zs ⊆[ xs ⊹ ys ]  → 
          xs ＃ ys → 
          --------------------------------------------
          Evidence Γ ((⦅ xs ⦆ ωxs) · (⦅ ys ⦆ ωys) ~ (⦅ zs ⦆ ωzs))
  n-refl :  
          --------------
          Evidence Γ (ρ₁ ≲ ρ₁)

  _n-⨾_ : 
          Evidence Γ (ρ₁ ≲ ρ₂) → Evidence Γ (ρ₂ ≲ ρ₃) →
          ---------------------------------------
          Evidence Γ (ρ₁ ≲ ρ₃)

  n-plusL≲ : 
        Evidence Γ (ρ₁ · ρ₂ ~ ρ₃) →
        ---------------------
        Evidence Γ (ρ₁ ≲ ρ₃)

  n-plusR≲ : 
        Evidence Γ (ρ₁ · ρ₂ ~ ρ₃) →
        ---------------------
        Evidence Γ (ρ₂ ≲ ρ₃)

  n-emptyR : 
             
        -------------------------
        Evidence Γ (ρ · ε ~ ρ)

  n-emptyL : 

        -------------------------
        Evidence Γ (ε · ρ ~ ρ)  

  n-map≲ : ∀ {ρ₁ ρ₂ : NormalType Δ R[ κ₁ ]}
               {F : NormalType Δ (κ₁ `→ κ₂)} →

             Evidence Γ (ρ₁ ≲ ρ₂) →
             {x y : NormalType Δ R[ κ₂ ]} → 
             x ≡ (F $' ρ₁) → 
             y ≡ F $' ρ₂ → 
             ---------------------------------
             Evidence Γ (x ≲ y)


  n-map· : ∀ {ρ₁ ρ₂ ρ₃ : NormalType Δ R[ κ₁ ]}
               
               {F : NormalType Δ (κ₁ `→ κ₂)} →

             Evidence Γ (ρ₁ · ρ₂ ~ ρ₃) →
             {x y z : NormalType Δ R[ κ₂ ]} → 
             x ≡ (F $' ρ₁) → 
             y ≡ F $' ρ₂ → 
             z ≡ F $' ρ₃ → 
             ---------------------------------
             Evidence Γ (x · y ~ z)

  n-complR-inert : ∀ {nsr : True (notRowLiteralNFs? ρ₂ ρ₁)} → 
    
             Evidence Γ (ρ₁ ≲ ρ₂) → 
             ----------------------
             Evidence Γ (ρ₁ · ((ρ₂ ∖ ρ₁) {nsr}) ~ ρ₂)

  n-complR :  ∀ {xs ys : RowLiteral (NormalType Δ κ)} → 
                  {ωxs : True (ordered? xs)} 
                  {ωys : True (ordered? ys)} → 
                  {ωzs : True (ordered? (ys ∖s xs))} → 
    
             Evidence Γ (⦅ xs ⦆ ωxs ≲ ⦅ ys ⦆ ωys) → 
             ----------------------
             Evidence Γ (⦅ xs ⦆ ωxs · ⦅ ys ∖s xs ⦆ ωzs ~ ⦅ ys ⦆ ωys)

  n-complL-inert : ∀ {nsr : True (notRowLiteralNFs? ρ₂ ρ₁)} → 
    
             Evidence Γ (ρ₁ ≲ ρ₂) → 
             ----------------------
             Evidence Γ (((ρ₂ ∖ ρ₁) {nsr}) · ρ₁ ~ ρ₂)

  n-complL :  ∀ {xs ys : RowLiteral (NormalType Δ κ)} → 
                  {ωxs : True (ordered? xs)} 
                  {ωys : True (ordered? ys)} → 
                  {ωzs : True (ordered? (ys ∖s xs))} → 
    
             Evidence Γ (⦅ xs ⦆ ωxs ≲ ⦅ ys ⦆ ωys) → 
             ----------------------
             Evidence Γ (⦅ ys ∖s xs ⦆ ωzs · ⦅ xs ⦆ ωxs ~ ⦅ ys ⦆ ωys)
  cast : π₁ ≡ π₂ → 
         Evidence Γ π₁ → 
         ----------------- 
         Evidence Γ π₂          

data EvidenceValue  {Δ : KEnv} (Γ : Env Δ) : (π : Pred (NormalType Δ R[ κ ])) → Evidence Γ π → Set where 

  n-incl :  ∀ {xs ys : RowLiteral (NormalType Δ κ)} → 
           {ωxs : True (ordered? xs)} 
           {ωys : True (ordered? ys)} → 

          (i : xs ⊆ ys) → 
          -----------------------
          EvidenceValue Γ (⦅ xs ⦆ ωxs ≲ ⦅ ys ⦆ ωys) (n-incl i)

  n-plus : ∀ {xs ys zs : RowLiteral (NormalType Δ κ)} → 
           {ωxs : True (ordered? xs)} 
           {ωys : True (ordered? ys)} 
           {ωzs : True (ordered? zs)} → 
          (i₁ : xs ⊆ zs) → 
          (i₂ : ys ⊆ zs) → 
          (i₃ : zs ⊆[ xs ⊹ ys ]) 
          (dsj : xs ＃ ys) → 
          --------------------------------------------------------------------

          EvidenceValue Γ ((⦅ xs ⦆ ωxs) · (⦅ ys ⦆ ωys) ~ (⦅ zs ⦆ ωzs)) (n-plus i₁ i₂ i₃ dsj)

          

--------------------------------------------------------------------------------
-- Mutually inductive terms, values, records, and record values

data Term {Δ : KEnv} (Γ : Env Δ) : NormalType Δ ★ → Set
data Value {Δ : KEnv}  {Γ : Env Δ} : ∀ {τ : NormalType Δ ★} → Term Γ τ → Set
data Record {Δ : KEnv} (Γ : Env Δ) : RowLiteral (NormalType Δ ★) → Set
data RecordValue {Δ : KEnv} (Γ : Env Δ) : (xs : RowLiteral (NormalType Δ ★)) → Record Γ xs → Set 

--------------------------------------------------------------------------------
-- Terms, indexed by normal forms

data Term {Δ = Δ} Γ   where
  ` : Var Γ τ → 
      --------
      Term Γ τ

  `λ : 

       Term (Γ , τ₁) τ₂ → 
       --------------
       Term Γ (τ₁ `→ τ₂)

  _·_ :

       Term Γ (τ₁ `→ τ₂) → 
       Term Γ τ₁ → 
       ---------
       Term Γ τ₂
  
  --------------
  -- System Fω

  Λ : 

      Term (Γ ,, κ) τ →
      -----------
      Term Γ (`∀ τ)

  _·[_] : 
  
          Term Γ (`∀ τ₂) →
          (τ₁ : NormalType Δ κ) → 
          ----------------
          Term Γ (τ₂ βₜNF[ τ₁ ])

  ------------------
  -- Recursive types

  In :
         ∀ F →
         Term Γ (F ·′ (μ F)) →
         -----------------
         Term Γ (μ F)

  Out :
           ∀ F →
           Term Γ (μ F) →
           --------------
           Term Γ (F ·′ (μ F))

  fix : Term Γ (τ `→ τ) →
        ------------------
        Term Γ τ

  ------------------
  -- Qualified types

  `ƛ : 

       Term (Γ ,,, π) τ → 
       --------------
       Term Γ (π ⇒ τ)

  _·⟨_⟩ : ∀ {π : Pred (NormalType Δ R[ κ ])} {τ : NormalType Δ ★} → 
  
        Term Γ (π ⇒ τ) →
        Evidence Γ π → 
        ----------------
        Term Γ τ

  ------------
  -- Rω labels

  -- label constants
  # : 

        ∀ (ℓ : NormalType Δ L) → 
        -------------------
        Term Γ (# ℓ)

  -------------
  -- Rω records

  -- Record singleton formation
  _Π▹ne_ : 
          (M₁ : Term Γ (# (ne l))) (M₂ : Term Γ υ) →
          ----------------------------------------
          Term Γ (Π (l ▹ⁿ υ))

  _Π▹_ : ∀ {l : Label}
          (M₁ : Term Γ (# (lab l))) (M₂ : Term Γ υ) →
          ----------------------------------------
          Term Γ (Π (l ▹ᴸ υ))

  -- Record singleton elimination
  _Π/ne_ :
          (M₁ : Term Γ (Π (l ▹ⁿ υ))) (M₂ : Term Γ (# (ne l))) →
          ----------------------------------------
          Term Γ υ

  _Π/_ : ∀ {l : Label} → 
          (M₁ : Term Γ (Π (l ▹ᴸ υ))) (M₂ : Term Γ (# (lab l))) →
          ----------------------------------------
          Term Γ υ

  prj : 
   
       (M : Term Γ (Π ρ₂)) → Evidence Γ (ρ₁ ≲ ρ₂) → 
       -------------------------------------
       Term Γ (Π ρ₁)
  
  _⊹_ : 

       (M₁ : Term Γ (Π ρ₁)) → (M₂ : Term Γ (Π ρ₂)) → Evidence Γ (ρ₁ · ρ₂ ~ ρ₃) → 
       ---------------------------------------------------------------------
       Term Γ (Π ρ₃)

  syn : 
    
        (ρ : NormalType Δ R[ κ ]) → 
        (φ : NormalType Δ (κ `→ ★)) → 
        (M : Term Γ (SynNF φ ρ)) → 
        ------------------------------------------------------------------
        Term Γ (Π (φ $' ρ))

  ana : 

        (ρ : NormalType Δ R[ κ ]) 
        (φ : NormalType Δ (κ `→ ★)) 
        (τ : NormalType Δ ★)
        (M : Term Γ (AnaNF φ ρ τ)) → 
        
        ------------------------------------------------------------------
        Term Γ (Σ (φ $' ρ) `→ τ)

  --------------
  -- Rω Variants

  -- Variant singleton formation
  _Σ▹ne_ : 
          (M₁ : Term Γ (# (ne l))) (M₂ : Term Γ υ) →
          ----------------------------------------
          Term Γ (Σ (l ▹ⁿ υ))

  _Σ▹_ : ∀ {l : Label}
          (M₁ : Term Γ (# (lab l))) (M₂ : Term Γ υ) →
          ----------------------------------------
          Term Γ (Σ (⦅ [ (l , υ) ] ⦆ tt))

  -- Variant singleton elimination
  _Σ/ne_ :
          (M₁ : Term Γ (Σ (l ▹ⁿ υ))) (M₂ : Term Γ (# (ne l))) →
          ----------------------------------------
          Term Γ υ

  _Σ/_ : ∀ {l : Label} → 
          (M₁ : Term Γ (Σ (⦅ [ (l , υ) ] ⦆ tt))) (M₂ : Term Γ (# (lab l))) →
          ----------------------------------------
          Term Γ υ

  inj : 
   
       (M : Term Γ (Σ ρ₁)) → Evidence Γ (ρ₁ ≲ ρ₂) → 
       -------------------------------------
       Term Γ (Σ ρ₂)
       
  _▿_ : 

       (M₁ : Term Γ (Σ ρ₁ `→ τ)) → (M₂ : Term Γ (Σ ρ₂ `→ τ)) → Evidence Γ (ρ₁ · ρ₂ ~ ρ₃) → 
       ---------------------------------------------------------------------
       Term Γ (Σ ρ₃ `→ τ)

  ----------------------------------------
  -- Values

  ⟨_⟩ : ∀ {xs : RowLiteral (NormalType Δ ★)} {ω : True (ordered? xs)} → 
          Record Γ xs → 
          ----------------------
          Term Γ (Π (⦅ xs ⦆ ω))

  ⟨_▹_⟩via_ : ∀ {xs : RowLiteral (NormalType Δ ★)} {ω : True (ordered? xs)} → 
        (l : Label) → (M : Term Γ τ) → (l , τ) ∈ xs → 
        -------------------------------------------
        Term Γ (Σ (⦅ xs ⦆ ω)) 

  {- -------------------------------------------------------
  #NOTE[Propositional conversion]
  ----------------------------------------------------------
  
  We add type index coercion of terms to the term syntax.
  This isn't strictly necessary: I can instead use the explicit
    conv = tr (Term _)
  defined below. Codifying `cast` into the term syntax helps prevent 
  stuck computation.
  
  Consider for instance the case for casts when renaming terms: 
    ren R (cast pf M) = cast (ap (renₜNF _) pf) (ren R M) 
  And now consider a term M : Term Γ₁ τ given by 
    M = cast pf N 
  where pf : υ ≡ τ and N : υ.
  Renaming this term by R : Renaming Γ₁ Γ₂ yields
    ren R M = ren R (cast pf N) = cast (ap (renₜNF _) pf) N 
  And denotation now computes definitionally to:
    ⟦ ren R M ⟧ = coerce (ap-⟦⟧ (ap (renₜNF _) pf)) ⟦ N ⟧
  However, had we instead defined N using conv
    M = conv pf N
  we would have 
    ⟦ ren R M ⟧ = ⟦ ren R (conv pf N) ⟧
  which is stuck not only on ren but on conv. E.g.,
  we need to transport by two separate lemmas:
   1. ⟦ ren R M ⟧ ≡ ⟦ M ⟧ (the renaming lemma)
   2. ⟦ conv pf N ⟧ ≡ coerce (ap-⟦⟧ pf) ⟦ N ⟧
  
  ## Coercion composition
  Adding `cast` to the term syntax changes the term
    (conv pf₀ ∘ conv pf₁ ∘ ... ∘ conv pfₙ) M
  into 
    (cast pf₀ ∘ cast pf₁ ∘ ... ∘ cast pfₙ) M.
  The difference is that the denotation of a cast can be (and is)
  specified to:
    ⟦ cast pf M ⟧ = coerce (ap-⟦⟧ pf) ⟦ M ⟧
  
  and hence we have that 
      ⟦ (cast pf₀ ∘ cast pf₁ ∘ ... ∘ cast pfₙ) M ⟧
    = coerce (ap-⟦⟧ pf₀) ⟦ (cast pf₁ ∘ ... ∘ cast pfₙ) M ⟧ 
    = coerce (ap-⟦⟧ pf₀) (coerce (ap-⟦⟧ pf₁) ⟦ (... ∘ cast pfₙ) M ⟧)
  whereas the following is stuck
      ⟦ (conv pf₀ ∘ conv pf₁ ∘ ... ∘ conv pfₙ) M ⟧ 
  and we must rewrite by the lemma above (that ⟦ conv pf N ⟧ ≡ coerce (ap-⟦⟧ pf) N).

  Nested coercions are a real sore thumb when proving denotational soundness. It
  is tempting, to add a structure to the argument of cast that induces a
  pre-order.  In particular, if we could write
    cast (pfₙ ⨾ ... ⨾ pf₀) M
  instead of 
    (cast pf₀ ∘ cast pf₁ ∘ ... ∘ cast pfₙ) M
  then we could have the denotation be
    coerce (ap-⟦⟧ (pfₙ ⨾ ... ⨾ pf₀)) ⟦ M ⟧ 
  instead of 
    coerce (ap-⟦⟧ pf₀) (coerce (ap-⟦⟧ pf₁) ⟦ (... ∘ cast pfₙ) M ⟧)
  At the moment I don't see any holes which make this so compelling, though,
  as to warrant whatever incidental complexity it adds.
  ----------------------------------------------------------
  -}

  cast : τ ≡ υ → 
        Term Γ τ → 
        ----------------- 
        Term Γ υ 


--------------------------------------------------------------------------------
-- Values

data Value {Δ = Δ} {Γ} where
  V-λ : 
          (M : Term (Γ , τ₂) τ₁) → 
          Value (`λ M)

  {- 
  #NOTE[Reduction under binders] 
  ------------------------------

  Chapman et al reduce under Λ, but doing so warrants a different strategy
  for progress. We would either:
  (1) state progress more generally for terms in environments that *contain
      no term variables*;
  (2) impose a *value restriction* to ensure that Λ {κ} M is well-formed
      only if M is a value:
      
      `Λ : {κ : Kind} → 
           (M : Term (Γ ,, κ) τ) → 
           {V : Value M} → 
           Term Γ (`∀ τ)
     
  (3) or, define neutral *terms* (whose reduction is blocked by a variable, analogous
      to neutral types) and prove progress for open terms. Then, prove that there
      are no neutral terms in an empty context, from which progress for closed terms
      follows.

  Of the three, the first is the least intrusive. But we instead choose to sidestep 
  these nuisances by by not reducing under Λ, λ, or ƛ at all.
-} 
  V-Λ :
          (M : Term (Γ ,, κ) τ) → 
        --   Value M → 
          Value (Λ M)

  V-ƛ :
          (M : Term (Γ ,,, π) τ) → 
          Value (`ƛ M)


  V-In : ∀ F →  
         {M : Term Γ (F ·′ (μ F))} → 
         Value M → 
         Value (In F M)

  V-# :   ∀ {l : NormalType Δ L} → 
          Value (# l)

  V-Π : {xs : RowLiteral (NormalType Δ ★)} {ω : True (ordered? xs)} → 
          (r : Record Γ xs) → 
          RecordValue Γ xs r → 
          Value (⟨_⟩ {xs = xs} {ω} r)

  V-Σ : ∀  {xs : RowLiteral (NormalType Δ ★)} {ω : True (ordered? xs)} → 
        (l : Label) → {M : Term Γ τ} → (V : Value M) → (i : (l , τ) ∈ xs) → 
        -------------------------------------------
        Value (⟨_▹_⟩via_ {ω = ω} l M i)       

  V-ana : (ρ : NormalType Δ R[ κ ]) 
          (φ : NormalType Δ (κ `→ ★)) 
          (τ : NormalType Δ ★) 
          (M : Term Γ (AnaNF φ ρ τ)) → 
        
          Value M → 
          ------------------------------------
          Value (ana ρ φ τ M)

  V-▿  : 
           {e : Evidence Γ (ρ₁ · ρ₂ ~ ρ₃)} 
           (M : Term Γ (Σ ρ₁ `→ τ)) (N : Term Γ (Σ ρ₂ `→ τ)) → 

            Value M → Value N → 
            ---------------------
            Value ((M ▿ N) e)

--------------------------------------------------------------------------------
-- Records and record values

data Record {Δ = Δ} Γ where 
  ∅     : Record Γ []

  _▹_⨾_ : {xs : RowLiteral (NormalType Δ ★)}
          (l : Label) →  
          Term Γ τ → 
          Record Γ xs → 
          Record Γ ((l , τ) ∷ xs)

data RecordValue {Δ = Δ} Γ where
  ∅     : RecordValue Γ [] ∅

  _▹_⨾_ : {xs : RowLiteral (NormalType Δ ★)} 
          {r : Record Γ xs} 
          (l : Label)
          {M : Term Γ τ} → 
          Value M → 
          RecordValue Γ xs r → 
          RecordValue Γ ((l , τ) ∷ xs) (l ▹ M ⨾ r) 

--------------------------------------------------------------------------------
-- Record membership
-- 
-- (l , M) ∈ᵣ rs denotes the membership of (l , M) in the record r.

data _∈ᵣ_ : {xs : RowLiteral (NormalType Δ ★) } → 
            (l : Label × Term Γ τ) → 
            Record Γ xs → Set where

  Here : {l : Label} 
         {τ : NormalType Δ ★} 
         {xs : RowLiteral (NormalType Δ ★)} 
         {M : Term Γ τ} 
         {rxs : Record Γ xs} → 
         (l , M) ∈ᵣ (l ▹ M ⨾ rxs)

  There : {l l' : Label} 
          {τ υ : NormalType Δ ★} 
          {xs : RowLiteral (NormalType Δ ★)} 
          {M : Term Γ τ} 
          {M' : Term Γ υ} 
          {rxs : Record Γ xs} → 
          (l , M) ∈ᵣ rxs → (l , M) ∈ᵣ (l' ▹ M' ⨾ rxs)
--------------------------------------------------------------------------------
-- Logical consistency
-- 
-- We'd like to state more simply that:
--   ¬ Term ∅ (Σ ε)
-- but we cannot destruct on such a term: Agda cannot infer if the type
-- application case M ·[ N ] is possible. So we must more narrowly argue that
-- there are no *values* with an empty type. A term normalization result would
-- get us the rest of the way.

no-empty-type : (M : Term ∅ (Σ ε)) → ¬ (Value M)
no-empty-type (⟨ l ▹ M ⟩via ()) (V-Σ l V i)

--------------------------------------------------------------------------------
-- Destructors for values 

getLabel : (M : Term Γ (Σ ρ)) → Value M → Label
getLabel M (V-Σ l v i) = l 

getValue : {ρ : NormalType Δ R[ ★ ]} (M : Term Γ (Σ ρ)) → Value M → Σ[ τ ∈ NormalType Δ ★ ] (Term Γ τ)
getValue M (V-Σ {τ = τ} l {M = N} v i) = τ , N

--------------------------------------------------------------------------------
-- Conversion helpers.

convVar : ∀ {τ₁ τ₂ : NormalType Δ ★} → τ₁ ≡ τ₂ → Var Γ τ₁ → Var Γ τ₂
convVar = tr (Var _)

convVar-≡ₜ : ∀ {τ₁ τ₂ : Type Δ ★} → τ₁ ≡ₜ τ₂ → Var Γ (⇓ τ₁) → Var Γ (⇓ τ₂)
convVar-≡ₜ eq x = convVar (soundness eq) x 

convPVar : ∀ {π₁ π₂ : Pred (NormalType Δ R[ κ ])} → π₁ ≡ π₂ → PVar Γ π₁ → PVar Γ π₂
convPVar = tr (PVar _)

conv : ∀ {τ₁ τ₂ : NormalType Δ ★} → τ₁ ≡ τ₂ → Term Γ τ₁ → Term Γ τ₂
conv = tr (Term _)

convEnt : ∀ {π₁ π₂ : Pred (NormalType Δ R[ κ ])} → π₁ ≡ π₂ → Evidence Γ π₁ → Evidence Γ π₂
convEnt = tr (Evidence _)

conv-≡ₜ⇓ : ∀ {τ₁ τ₂ : Type Δ ★} → τ₁ ≡ₜ τ₂ → Term Γ (⇓ τ₁) → Term Γ (⇓ τ₂)
conv-≡ₜ⇓ eq = conv (soundness eq)

conv-≡ₜ⇑ : ∀ {τ₁ τ₂ : NormalType Δ ★} → 
           ⇑ τ₁ ≡ₜ ⇑ τ₂ → 
           Term Γ τ₁ → Term Γ τ₂
conv-≡ₜ⇑ {τ₁ = τ₁} {τ₂} eq = conv (stability τ₁ ⁻¹ ○ soundness eq ○ stability τ₂) 
