-- #TODO[Add safe flag back once holes are filled]
-- {-# OPTIONS --safe #-}

module ROmega.Semantics.Reduction where

open import ROmega.Prelude


open import ROmega.Kinds.Syntax


open import ROmega.Types.Syntax
open import ROmega.Types.SynAna
open import ROmega.Types.Renaming
open import ROmega.Types.Substitution

open import ROmega.NormalTypes.Syntax
open import ROmega.NormalTypes.SynAna0
open import ROmega.NormalTypes.SynAna
open import ROmega.NormalTypes.Renaming
open import ROmega.NormalTypes.Substitution
open import ROmega.NormalTypes.Properties.Renaming
open import ROmega.NormalTypes.Properties.Substitution

open import ROmega.Terms.Syntax
open import ROmega.Terms.Renaming
open import ROmega.Terms.Entailment
open import ROmega.Terms.Substitution

open import ROmega.NbE.Normalization
open import ROmega.NbE.Renaming

open import ROmega.Metatheory.NbE.Consistency
open import ROmega.Metatheory.NbE.Soundness

open import ROmega.Kinds.GVars
open import ROmega.Terms.GVars

open import ROmega.Types.Renaming

--------------------------------------------------------------------------------
{- #NOTE[Declarative vs. algorithmic reduction]

The reduction rules for projection, concatenation, and synthesis
are algorithmic: 
- prj ⟨ r₂ ⟩ (n-incl i) —→ ⟨ (project r₂ i) ⟩ 
- (⟨ r₁ ⟩ ⊹ ⟨ r₂ ⟩) (n-plus i₁ i₂ i₃ dsj) —→ ⟨ (r₁ ⊹⊹ r₂) i₃ ⟩ 
- syn ρ M —→ ⟨ synthesize ρ M ⟩ 
Which is okay (this is the same as for β-substitution, after all!),
but could instead be given declaratively.

Declarative rules for project:
when ρ₁ = []:
  prj r₂ i —→ ⟨ ∅ ⟩  
When ρ₁ = ((l , τ) ∷ ρ₁):
  prj r₂ i —→   ⟨ l ▸ (get r₂ (i (l , τ) (here refl) .fst) ⨾ ∅ ⟩ 
              ⊹ prj r₂ (truncate-⊆ i)
For concatenation:
When ρ₃ = []:
  (⟨ r₁ ⟩ ⊹ ⟨ r₂ ⟩) (n-plus i₁ i₂ i₃ dsj) —→ ⟨ ∅ ⟩ 
When ρ₃ = (l , τ) ∶∶ zs and i₃ (l , τ) = left i-ρ₁:
  (⟨ r₁ ⟩ ⊹ ⟨ r₂ ⟩) (n-plus i₁ i₂ i₃ dsj) —→ 
       ⟨ l ▹ (get r₁ i-ρ₁ .fst) ⨾ ∅ ⟩ 
    ⊹ (⟨ r₁ ⟩ ⊹ ⟨ r₂ ⟩) (n-plus i₁ i₂ (truncate-⊆-or i₃) dsj)
When ρ₃ = (l , τ) ∶∶ zs and i₃ (l , τ) = right i-ρ₂:
  (⟨ r₁ ⟩ ⊹ ⟨ r₂ ⟩) (n-plus i₁ i₂ i₃ dsj) —→ 
       ⟨ l ▹ (get r₂ i-ρ₂ .fst) ⨾ ∅ ⟩ 
    ⊹ (⟨ r₁ ⟩ ⊹ ⟨ r₂ ⟩) (n-plus i₁ i₂ (truncate-⊆-or i₃) dsj)

And for synthesis:
... 

The declarative rules are a bit tiresome in that an algorithmic treatment 
can reduce a **Term** to a **Record**, whereas the typed reduction relation 
must relate **Term**s to **Term**s. This means we must frequently
concatenate records rather than define them by extension. 
For example, in projection, we must write:
  prj r₂ i —→   ⟨ l ▸ (get r₂ (i (l , τ) (here refl) .fst) ⨾ ∅ ⟩ 
              ⊹ prj r₂ (truncate-⊆ i)
rather than the simpler 
  ⟨ l ▸ (get r₂ (i (l , τ) (here refl) .fst) ⨾ prj r₂ (truncate-⊆ i) ⟩ 
since the latter is ill-typed.

I think it's much simpler to use the algorithmic presentation here,
but the declarative presentation in prose. -} 
--------------------------------------------------------------------------------
-- Algorithmic projection

-- If (l , τ) ∈ xs then there exists M : Term Γ τ in rxs
get : ∀ {l : Label} {xs : RowLiteral (NormalType Δ ★)} (rxs : Record Γ xs) → 
      (l , τ) ∈ xs → 
      Σ[ M ∈ Term Γ τ ] ((l , M) ∈ᵣ rxs)
get ∅ ()
get {τ = τ} {l = l} {xs} (l ▹ M ⨾ rxs) (here refl) = M , Here
get (l ▹ M ⨾ rxs) (there i) = map₂ There (get rxs i)

project :  ∀ {xs ys : RowLiteral (NormalType Δ (★ {ι}))} → 
            (rys : Record Γ ys) → 
            xs ⊆ ys →
            Record Γ xs 
project {xs = []} rys i = ∅
project {xs = (l , τ) ∷ xs} {ys} rys i = 
  l ▹ (get rys (i (l , τ) (here refl)) .fst) ⨾  project rys (truncate-⊆ i)

--------------------------------------------------------------------------------
-- Algorithmic concatenation

_⊹⊹_ : ∀ {xs ys zs : RowLiteral (NormalType Δ (★ {ι}))} → 
            (rxs : Record Γ xs) → 
            (rys : Record Γ ys) → 
            zs ⊆[ xs ⊹ ys ] → 
            Record Γ zs 
_⊹⊹_ {zs = []} rxs rys i₃ = ∅
_⊹⊹_ {zs = (l , τ) ∷ zs} rxs rys i₃ with i₃ (l , τ) (here refl) 
... | left inxs  = l ▹ (get rxs inxs .fst) ⨾ (rxs ⊹⊹ rys) (truncate-⊆-or i₃) 
... | right inys = l ▹ (get rys inys .fst) ⨾ (rxs ⊹⊹ rys) (truncate-⊆-or i₃) 

--------------------------------------------------------------------------------
-- #NOTE[Algorithmic synthesis: recursion over subrows]
-- It would seem more straightforward to instead define synthesize₀ via recursion
-- on xs, as so:
--   synthesize₀ [] {ω} M = ∅
--   synthesize₀ ((l , τ) ∷ xs) {ω} M = 
--     l ▹ cast 
--         (saturate-Syn₀ (⦅ (l , τ) ∷ xs ⦆ ω) l τ) 
--         (M ·[ lab l ] ·[ τ ]) ·⟨ n-incl (∈→⊆ (here refl)) ⟩ · (# (lab l)) 
--     ⨾ synthesize₀ xs {ωmap ordered-cons ω} {!   !}
-- But the hole in the recursive case is frustrating: as xs has gotten smaller,
-- the body of Syn is now for a smaller row. That is, we have
--   M : SynNF₀ Γ (⦅ (l , τ) ∷ xs ⦆ ω)
-- But we need
--   M′ : SynNF₀ Γ (⦅ xs ⦆ (ωmap ordered-cons ω)).
-- Yet this is sily: M isn't, as a term, behaviorally changing. It just needs
-- to accomodate different type indices. Not only is a definition to re-base M tedious, e.g.:
--   rebase : SynNF₀ Γ (⦅ (l , τ) ∷ xs ⦆ ω) → SynNF₀ Γ (⦅ xs ⦆ (ωmap ordered-cons ω))
-- but it also complicates the semantic soundness proof.
-- 
-- The alternative is to iterate over xs, a copy of ys, knowing that xs ⊆
-- ys. Then xs is permitted to vary down to an empty row, while ys, which
-- indexes M, remains the same.  Now the recursive case needn't manipulate M. In
-- essence, we are recursing on a subrow, analogous to strong induction.
-- 

--------------------------------------------------------------------------------
-- Algorithmic syn₀thesis

go-syn₀ : (xs : RowLiteral (NormalType Δ (★ {ι})))
         (ys : RowLiteral (NormalType Δ (★ {ι})))
         {ωys : True (ordered? ys)} → 
         xs ⊆ ys → 
         Term Γ (SynNF₀ (⦅ ys ⦆ ωys)) → 
         Record Γ xs
go-syn₀ [] ys 𝒾 M = ∅
go-syn₀ ((l , τ) ∷ xs) ys {ωys} 𝒾 M = 
  l ▹ cast 
        (saturate-Syn₀ (⦅ ys ⦆ ωys) l τ) 
        (M ·[ lab l ] ·[ τ ]) 
        ·⟨ n-incl (∈→⊆ (𝒾 (l , τ) (here refl))) ⟩ 
        · (# (lab l)) 
  ⨾ go-syn₀ xs ys {ωys} (truncate-⊆ 𝒾) M 
                       
synthesize₀ : (xs : RowLiteral (NormalType Δ (★ {ι}))) 
              {ω : True (ordered? xs)} → 
              Term Γ (SynNF₀ (⦅ xs ⦆ ω)) → 
              Record Γ xs
synthesize₀ xs {ω} M = go-syn₀ xs xs {ω} refl-⊆ M                 

--------------------------------------------------------------------------------
-- Algorithmic synthesis

go-syn : (φ : NormalType Δ (κ `→ ★ {ι}))
         (xs ys : RowLiteral (NormalType Δ κ)) 
         {ωys : True (ordered? ys)} → 
         xs ⊆ ys → 
         Term Γ (SynNF φ (⦅ ys ⦆ ωys)) → 
         Record Γ (φ $′ xs)
go-syn _ [] ys 𝒾 M = ∅
go-syn φ ((l , τ) ∷ xs) ys {ωys} 𝒾 M = 
  l ▹ cast 
        (saturate-Syn φ (⦅ ys ⦆ ωys) l τ
        ○ (refl ⇒ₐₚ 
           refl →ₐₚ 
           stability-·′ φ τ))
        (M ·[ lab l ] ·[ τ ]) 
        ·⟨ n-incl (∈→⊆ (𝒾 (l , τ) (here refl))) ⟩ 
        · # (lab l) 
  ⨾ go-syn φ xs ys {ωys} (truncate-⊆ 𝒾) M 
                       
synthesize : (φ : NormalType Δ (κ `→ ★ {ι}))
             (xs : RowLiteral (NormalType Δ κ)) 
             {ω : True (ordered? xs)} →
             Term Γ (SynNF φ (⦅ xs ⦆ ω)) → 
             Record Γ (φ $′ xs) 
synthesize φ xs {ω} M = go-syn φ xs xs {ω} refl-⊆ M                 

--------------------------------------------------------------------------------
-- Reduction of entailments in an empty context

infixr 0 _=⇒_
data _=⇒_ : ∀ {π : NormalPred Δ R[ κ ]} → Evidence Γ π → Evidence Γ π → Set where
  
  ξ-⨾₁ : ∀ {ρ₁ ρ₂ ρ₃ : NormalType Δ R[ κ₁ ]}
               {M M' : Evidence Γ (ρ₁ ≲ ρ₂)}
               {N : Evidence Γ (ρ₂ ≲ ρ₃)} → 

             M =⇒ M' →
             ------------
              (M n-⨾ N) =⇒ (M' n-⨾ N)

  ξ-⨾₂ : ∀ {ρ₁ ρ₂ ρ₃ : NormalType Δ R[ κ₁ ]}
               {M : Evidence Γ (ρ₁ ≲ ρ₂)}
               {N N' : Evidence Γ (ρ₂ ≲ ρ₃)} → 

             N =⇒ N' →
             ------------
              (M n-⨾ N) =⇒ (M n-⨾ N')

  ξ-plusL≲ : ∀ {ρ₁ ρ₂ ρ₃ : NormalType Δ R[ κ₁ ]}
            {M M' : Evidence Γ (ρ₁ ∙ ρ₂ ~ ρ₃)} →

            M =⇒ M' →
            -----------
            n-plusL≲ M =⇒ n-plusL≲ M'

  ξ-plusR≲ : ∀ {ρ₁ ρ₂ ρ₃ : NormalType Δ R[ κ₁ ]}
            {M M' : Evidence Γ (ρ₁ ∙ ρ₂ ~ ρ₃)} →

            M =⇒ M' →
            -----------
            n-plusR≲ M =⇒ n-plusR≲ M'
        


  ξ-map≲ : ∀ {ρ₁ ρ₂ : NormalType Δ R[ κ₁ ]}
               {F : NormalType Δ (κ₁ `→ κ₂)} →

             (N N' : Evidence Γ (ρ₁ ≲ ρ₂)) →
             {x y : NormalType Δ R[ κ₂ ]} → 
             (eq₁ : x ≡ (F $' ρ₁)) → 
             (eq₂ : y ≡ F $' ρ₂) → 
             
            N =⇒ N' → 
            ------------------------------------------
             n-map≲ {F = F} N eq₁ eq₂ =⇒ n-map≲ {F = F} N' eq₁ eq₂


  ξ-map· : ∀ {ρ₁ ρ₂ ρ₃ : NormalType Δ R[ κ₁ ]}
               {F : NormalType Δ (κ₁ `→ κ₂)} →

             (N N' : Evidence Γ (ρ₁ ∙ ρ₂ ~ ρ₃)) →
             {x y  z : NormalType Δ R[ κ₂ ]} → 
             (eq₁ : x ≡ (F $' ρ₁)) → 
             (eq₂ : y ≡ F $' ρ₂) → 
             (eq₃ : z ≡ F $' ρ₃) → 
             
            N =⇒ N' → 
            ------------------------------------------
             n-map· {F = F} N eq₁ eq₂ eq₃ =⇒ n-map· {F = F} N' eq₁ eq₂ eq₃


  ξ-complR : ∀ {xs ys : RowLiteral (NormalType Δ κ)}
              {ωxs : True (ordered? xs)} 
              {ωys : True (ordered? ys)}
              {ωzs : True (ordered? (ys ∖s xs))} → 
             (N N' : Evidence Γ (⦅ xs ⦆ ωxs ≲ ⦅ ys ⦆ ωys)) →

            N =⇒ N' → 
            ------------------------------------------
             n-complR {ωzs = ωzs} N =⇒ n-complR N'

  ξ-complL : ∀ {xs ys : RowLiteral (NormalType Δ κ)}
              {ωxs : True (ordered? xs)} 
              {ωys : True (ordered? ys)}
              {ωzs : True (ordered? (ys ∖s xs))} → 
             (N N' : Evidence Γ (⦅ xs ⦆ ωxs ≲ ⦅ ys ⦆ ωys)) →

            N =⇒ N' → 
            ------------------------------------------
             n-complL {ωzs = ωzs} N =⇒ n-complL N'
     
  ------------------------------------------------------------
  -- Computational rules

  δ-refl : ∀ (xs : RowLiteral (NormalType Δ κ)) (ω : True (ordered? xs)) → 

         ----------------------------------------------------------
         _=⇒_ {Γ = Γ} (n-refl {ρ₁ = ⦅ xs ⦆ ω}) (n-incl (λ _ i → i))
  δ-emptyR : ∀ {xs : RowLiteral (NormalType Δ κ)} {ω : True (ordered? xs)} → 

           n-emptyR =⇒ n-plus {Γ = Γ} {xs = xs} {ωxs = ω} (λ _ i → i) (λ x ()) (λ _ i → left i) (λ l _ ())

  δ-emptyL : ∀ {ys : RowLiteral (NormalType Δ κ)} {ωys : True (ordered? ys)} → 

           n-emptyL =⇒ n-plus {Γ = Γ} {ys = ys} {ωys = ωys} (λ x ()) (λ _ i → i) (λ _ i → right i) (λ l ())

  δ-⨾ : {Δ : KEnv ιΔ} {κ : Kind ικ}
        {Γ : Env Δ ιΓ} 
        {xs ys zs : RowLiteral (NormalType Δ κ)}
        {ωxs : True (ordered? xs)} 
        {ωys : True (ordered? ys)} 
        {ωzs : True (ordered? zs)}

        (i₁ : xs ⊆ ys) 
        (i₂ : ys ⊆ zs) → 
        ----------------------------------------------------------------------------------------------
        _n-⨾_ (n-incl {Γ = Γ} {ωxs = ωxs} {ωys = ωys} i₁) (n-incl {ωys = ωzs} i₂) =⇒ n-incl (i₁ ○ i₂)

  δ-plusL≲ : ∀ {xs ys zs : RowLiteral (NormalType Δ κ)}
            {ωxs : True (ordered? xs)} 
            {ωys : True (ordered? ys)} 
            {ωzs : True (ordered? zs)}

            (i₁ : xs ⊆ zs)
            (i₂ : ys ⊆ zs) 
            (i₃ : zs ⊆[ xs ⊹ ys ])
            (dsj : xs ＃ ys) →

            ----------------------------------------------------------------------------
            n-plusL≲ (n-plus {Γ = Γ} {ωxs = ωxs} {ωys} {ωzs} i₁ i₂ i₃ dsj) =⇒ n-incl i₁

  δ-plusR≲ : ∀ {xs ys zs : RowLiteral (NormalType Δ κ)}
            {ωxs : True (ordered? xs)} 
            {ωys : True (ordered? ys)} 
            {ωzs : True (ordered? zs)}

            (i₁ : xs ⊆ zs)
            (i₂ : ys ⊆ zs) 
            (i₃ : zs ⊆[ xs ⊹ ys ]) → 
            (dsj : xs ＃ ys) →
            ----------------------------------------------------------------------------
            n-plusR≲ (n-plus {Γ = Γ} {ωxs = ωxs} {ωys} {ωzs} i₁ i₂ i₃ dsj) =⇒ n-incl i₂

  δ-map≲ : ∀ {xs ys : RowLiteral (NormalType Δ κ₁)}
            {ωxs : True (ordered? xs)} 
            {ωys : True (ordered? ys)}
            {F : NormalType Δ (κ₁ `→ κ₂)} → 
            (i : xs ⊆ ys) → 
            
            
            ------------------------------
            n-map≲ {F = F} (n-incl {Γ = Γ} {ωxs = ωxs} {ωys} i) refl refl  =⇒ 
            n-incl (⊆-cong _ _ (sym ∘ stability-map F) i)

  δ-map· : {xs ys zs : RowLiteral (NormalType Δ κ₁)}
           {ωxs : True (ordered? xs)} 
           {ωys : True (ordered? ys)}
           {ωzs : True (ordered? zs)}
           {F : NormalType Δ (κ₁ `→ κ₂)} 
           (i₁ : xs ⊆ zs) 
           (i₂ : ys ⊆ zs) 
           (i₃ : zs ⊆[ xs ⊹ ys ]) 
           (dsj : xs ＃ ys) →             
           ------------------------------
            n-map· {F = F} 
              (n-plus {Γ = Γ} {ωxs = ωxs} {ωys} {ωzs} i₁ i₂ i₃ dsj) 
              refl refl refl  =⇒ 
            n-plus 
              (⊆-cong _ _ (sym ∘ stability-map F) i₁) 
              (⊆-cong _ _ (sym ∘ stability-map F) i₂) 
              (⊆-cong-or _ _ (sym ∘ stability-map F) i₃)
              (mapPreserves＃ _ _ (sym ∘ stability-map F) xs ys dsj)

  δ-complR : {xs ys : RowLiteral (NormalType Δ κ₁)}
             {ωxs : True (ordered? xs)} 
             {ωys : True (ordered? ys)}
             {ωzs : True (ordered? (ys ∖s xs))}

            (i : xs ⊆ ys) → 
            -----------------------------------------------------------------------------------------
            n-complR {Γ = Γ} {ωzs = ωzs} (n-incl {ωxs = ωxs} {ωys} i) =⇒ 
            n-plus 
              i 
              (∖s-mono ys xs) 
              (∖s-mono-orᵣ ys xs {toWitness ωys} i)
              (disjoint-∖s ys xs)
    

  δ-complL :  ∀ {xs ys : RowLiteral (NormalType Δ κ₁)}
            {ωxs : True (ordered? xs)} 
            {ωys : True (ordered? ys)}
            {ωzs : True (ordered? (ys ∖s xs))}
            (i : xs ⊆ ys) → 

            -----------------------------------------------------------------------------------------
            n-complL {Γ = Γ} {ωzs = ωzs} (n-incl {ωxs = ωxs} {ωys} i) =⇒ 
            n-plus 
              (∖s-mono ys xs) 
              i
              (∖s-mono-orₗ ys xs {toWitness ωys} i)
              (＃-sym (disjoint-∖s ys xs ))

  δ-cast : (n : Evidence Γ π) → 
           cast refl n =⇒ n 

-- --------------------------------------------------------------------------------
-- -- Small step semantics.

infixr 1 _—→_ _—→ᵣ_


data _—→_ : Term Γ τ → Term Γ τ → Set
data _—→ᵣ_ : ∀ {xs : RowLiteral (NormalType Δ (★ {ι}))} → Record Γ xs → Record Γ xs → Set where

  ξ-record₁ : ∀ {l} {xs} {M : Term Γ τ} {r r' : Record Γ xs} → 

              
           r —→ᵣ r' → 
           ------------------------------
           (l ▹ M ⨾ r) —→ᵣ (l ▹ M ⨾ r') 
  
  ξ-record₂ : ∀ {l} {xs} {M M' : Term Γ τ} {r : Record Γ xs} → 

           (M —→ M') → 
           ------------------------------
           (l ▹ M ⨾ r) —→ᵣ (l ▹ M' ⨾ r) 

data _—→_ where
  -- congruence rules
  ξ-·1 : ∀ {M₁ M₂ : Term Γ (τ₁ `→ τ₂)} {N : Term Γ τ₁} →
           M₁ —→ M₂ →
           -----------------
           M₁ · N —→ M₂ · N

  ξ-·2 : ∀ {M : Term Γ (τ₁ `→ τ₂)} {N₁ N₂ : Term Γ τ₁} →
           N₁ —→ N₂ →
           -----------------
           M · N₁ —→ M · N₂

  ξ-·[] : ∀ {τ'} {M₁ M₂ : Term Γ (`∀ τ)} →
            M₁ —→ M₂ →
            ------------------------
            M₁ ·[ τ' ] —→ M₂ ·[ τ' ]

  ξ-·⟨⟩ : ∀ {M₁ M₂ : Term Γ (π ⇒ τ)} {e : Evidence Γ π} →
            M₁ —→ M₂ →
            ------------------------
            M₁ ·⟨ e ⟩ —→ M₂ ·⟨ e ⟩

  ξ-Π▹₁ : ∀ {l : Label}
            (M : Term Γ τ) (ℓ₁ ℓ₂ : Term Γ {ι = ι} (# (lab l)))  →

             ℓ₁ —→ ℓ₂ → 
             -----------------------
             (ℓ₁ Π▹ M) —→ (ℓ₂ Π▹ M)

  ξ-Σ : ∀ {xs : RowLiteral (NormalType Δ ★)} {ω : True (ordered? xs)}
             {l : Label} (M₁ M₂ : Term Γ τ) (i : (l , τ) ∈ xs) → 

        M₁ —→ M₂ → 
        ------------------------------------
        ⟨_▹_⟩via_ {xs = xs} {ω} l M₁ i —→ ⟨_▹_⟩via_ {xs = xs} {ω} l M₂ i

  ξ-Π/₁ : ∀  {l : Label}
            (M₁ M₂ : Term Γ (Π (l ▹ᴸ τ))) (ℓ : Term Γ {ι = ι} (# (lab l)))  → 

             M₁ —→ M₂ → 
             -----------------------
             (M₁ Π/ ℓ) —→ (M₂ Π/ ℓ)        

  ξ-Π/₂ : ∀  {l : Label}
            (M : Term Γ (Π (l ▹ᴸ τ))) (ℓ₁ ℓ₂ : Term Γ {ι = ι} (# (lab l)))  → 

             ℓ₁ —→ ℓ₂ → 
             -----------------------
             (M Π/ ℓ₁) —→ (M Π/ ℓ₂)        

  ξ-Σ▹₁ : ∀ {l : Label}
            (M : Term Γ τ) (ℓ₁ ℓ₂ : Term Γ {ι = ι} (# (lab l)))  → 

             ℓ₁ —→ ℓ₂ → 
             -----------------------
             (ℓ₁ Σ▹ M) —→ (ℓ₂ Σ▹ M)

  ξ-Σ/₁ : ∀  {l : Label}
            (M₁ M₂ : Term Γ (Σ (l ▹ᴸ τ))) (ℓ : Term Γ {ι = ι} (# (lab l)))  → 

             M₁ —→ M₂ → 
             -----------------------
             (M₁ Σ/ ℓ) —→ (M₂ Σ/ ℓ)        

  ξ-Σ/₂ : ∀  {l : Label}
            (M : Term Γ (Σ (l ▹ᴸ τ))) (ℓ₁ ℓ₂ : Term Γ {ι = ι} (# (lab l)))  → 

             ℓ₁ —→ ℓ₂ → 
             -----------------------
             (M Σ/ ℓ₁) —→ (M Σ/ ℓ₂)           

  ξ-prj : ∀ 
            (M₁ M₂ : Term Γ (Π ρ₂)) (e : Evidence Γ (ρ₁ ≲ ρ₂)) → 

            M₁ —→ M₂ → 
            ------------ 
            prj M₁ e —→ prj M₂ e

  ξ-prj⇒ : ∀ 
            (M : Term Γ (Π ρ₂)) (e₁ e₂ : Evidence Γ (ρ₁ ≲ ρ₂)) → 

            e₁ =⇒ e₂ → 
            ------------ 
            prj M e₁ —→ prj M e₂

  ξ-inj : ∀ 
            (M₁ M₂ : Term Γ (Σ ρ₁)) (e : Evidence Γ (ρ₁ ≲ ρ₂)) → 

            M₁ —→ M₂ → 
            ------------ 
            inj M₁ e —→ inj M₂ e

  ξ-inj⇒ : ∀ 
            (M : Term Γ (Σ ρ₁)) (e₁ e₂ : Evidence Γ (ρ₁ ≲ ρ₂)) → 

            e₁ =⇒ e₂ → 
            ------------ 
            inj M e₁ —→ inj M e₂

  ξ-⊹₁ : ∀
         (M₁ M₂ : Term Γ (Π ρ₁)) (N : Term Γ (Π ρ₂)) 
         (e : Evidence Γ (ρ₁ ∙ ρ₂ ~ ρ₃)) → 
    
         (M₁ —→ M₂) → 
         (M₁ ⊹ N) e —→ (M₂ ⊹ N) e

  ξ-⊹₂ : ∀
         (M : Term Γ (Π ρ₁)) (N₁ N₂ : Term Γ (Π ρ₂)) 
         (e : Evidence Γ (ρ₁ ∙ ρ₂ ~ ρ₃)) → 
    
       (N₁ —→ N₂) → 
       (M ⊹ N₁) e —→ (M ⊹ N₂) e

  ξ-⊹₃ : ∀
         (M : Term Γ (Π ρ₁)) (N : Term Γ (Π ρ₂)) 
         (e₁ e₂ : Evidence Γ (ρ₁ ∙ ρ₂ ~ ρ₃)) → 
    
       (e₁ =⇒ e₂) → 
       (M ⊹ N) e₁ —→ (M ⊹ N) e₂

  ξ-▿₁ : ∀
         (M₁ M₂ : Term Γ (Σ ρ₁ `→ τ)) (N : Term Γ (Σ ρ₂ `→ τ)) 
         (e : Evidence Γ (ρ₁ ∙ ρ₂ ~ ρ₃)) → 
    
       (M₁ —→ M₂) → 
       (M₁ ▿ N) e —→ (M₂ ▿ N) e

  ξ-▿₂ : 

         (M : Term Γ (Σ ρ₁ `→ τ)) (N₁ N₂ : Term Γ (Σ ρ₂ `→ τ)) 
         (e : Evidence Γ (ρ₁ ∙ ρ₂ ~ ρ₃)) → 
    
       (N₁ —→ N₂) → 
       (M ▿ N₁) e —→ (M ▿ N₂) e

  ξ-▿₃ : 

         (M : Term Γ (Σ ρ₁ `→ τ)) (N : Term Γ (Σ ρ₂ `→ τ)) 
         (e₁ e₂ : Evidence Γ (ρ₁ ∙ ρ₂ ~ ρ₃)) → 
    
         (e₁ =⇒ e₂) → 
         (M ▿ N) e₁ —→ (M ▿ N) e₂

  ξ-Syn : (ρ : NormalType Δ R[ κ ]) → 
          (φ : NormalType Δ (κ `→ (★ {ι}))) → 
          (M₁ M₂ : Term Γ (SynNF φ ρ)) →

          M₁ —→ M₂ → 
          ------------
          syn ρ φ M₁ —→ syn ρ φ M₂

  ξ-Ana : (ρ : NormalType Δ R[ κ ]) → 
          (φ : NormalType Δ (κ `→ (★ {ι₁}))) → 
          (τ : NormalType Δ (★ {ι₂})) → 
          -- (eq : Σ (φ $' ρ) ≡ υ) →
          (M₁ M₂ : Term Γ (AnaNF φ ρ τ)) →
          M₁ —→ M₂ → 
          ------------
          ana ρ φ τ M₁ —→ ana ρ φ τ M₂  

  ξ-Ana₀ : (ρ : NormalType Δ R[ (★ {ℓ}) ]) →
          (τ : NormalType Δ (★ {ι})) → 
          (M₁ M₂ : Term Γ (AnaNF₀ ρ τ)) →
          M₁ —→ M₂ → 
          ------------
          ana₀ ρ τ M₁ —→ ana₀ ρ τ M₂  

  ξ-Syn₀ : (ρ : NormalType Δ R[ (★ {ℓ}) ]) →
           (M₁ M₂ : Term Γ (SynNF₀ ρ)) →

           M₁ —→ M₂ → 
           ------------
           syn₀ ρ M₁ —→ syn₀ ρ M₂  


  ξ-⟨⟩ : ∀  {xs : RowLiteral (NormalType Δ (★ {ι}))} {ω : True (ordered? xs)} {r r' : Record Γ xs} → 

              
           r —→ᵣ r' → 
           ------------------------------
           (⟨_⟩ {ω = ω} r) —→ (⟨_⟩ {ω = ω} r')

  ----------------------------------------
  -- computational rules

  β-λ : ∀ {M : Term (Γ , τ₁) τ₂} {N : Term Γ τ₁} →
          
          -----------------------
          (`λ M) · N —→ M β[ N ]

  β-Λ : ∀ {τ₁ τ₂} {M : Term (Γ ,, κ) {ι = ι} τ₂}  →

          --------------------------
          Λ M ·[ τ₁ ] —→ M β·[ τ₁ ]

  β-ƛ : ∀ {M : Term (Γ ,,, π) τ} {e : Evidence Γ π} →
          
          -----------------------
          (`ƛ M) ·⟨ e ⟩ —→ (M βπ[ e ])

  δ-Π▹ : ∀ {l : Label} → 
           (M : Term Γ τ) →
           ((# (lab {ι = ι} l)) Π▹ M) —→ (⟨ (l ▹ M ⨾ ∅) ⟩)

  δ-Σ▹ : ∀ {l : Label} → 
           (M : Term Γ τ) →
           ((# (lab {ι = ι} l)) Σ▹ M) —→ (⟨_▹_⟩via_ {xs = [ (l , τ) ]} l M (here refl))

  δ-Π/ : ∀ {l : Label} (M : Term Γ τ) (ℓ : Term Γ {ι = ι} (# (lab l))) → 

        ---------------------------
        (⟨ l ▹ M ⨾ ∅ ⟩ Π/ ℓ) —→ M

  δ-Σ/ : ∀ {l : Label} (M : Term Γ τ) (ℓ : Term Γ {ι = ι} (# (lab l))) → 

        ---------------------------
        ((⟨ l ▹ M ⟩via (here refl)) Σ/ ℓ) —→ M

  δ-prj : ∀ {xs ys : RowLiteral (NormalType Δ (★ {ι}))} → 
            {ωxs : True (ordered? xs)} {ωys : True (ordered? ys)} →
            (rys : Record Γ ys) → 
            (i : xs ⊆ ys) → 
            ---------------------------
            prj (⟨_⟩ {ω = ωys} rys) (n-incl {ωxs = ωxs} i) —→ 
            ⟨ (project rys i) ⟩ 

  δ-inj : ∀ {xs ys : RowLiteral (NormalType Δ ★)} → 
            {ωxs : True (ordered? xs)} {ωys : True (ordered? ys)} →
            (l : Label) (M : Term Γ τ) → 
            (i : xs ⊆ ys)
            (h : (l , τ) ∈ xs) → 
            ---------------------------
            inj (⟨ l ▹ M ⟩via h) (n-incl {ωxs = ωxs} {ωys} i) —→ ⟨_▹_⟩via_ {ω = ωys} l M (i (l , τ) h)

  δ-⊹ : ∀ {xs ys zs : RowLiteral (NormalType Δ (★ {ι}))} → 
          {ωxs : True (ordered? xs)} 
          {ωys : True (ordered? ys)}
          {ωzs : True (ordered? zs)} →
          (r₁ : Record Γ xs) (r₂ : Record Γ ys) → 
          (i₁ : xs ⊆ zs) 
          (i₂ : ys ⊆ zs) 
          (i₃ : zs ⊆[ xs ⊹ ys ])
          (dsj : xs ＃ ys) → 


        ---------------------------------------------
        (⟨ r₁ ⟩ ⊹ ⟨ r₂ ⟩) (n-plus {ωxs = ωxs} {ωys = ωys} {ωzs} i₁ i₂ i₃ dsj) —→ ⟨ (r₁ ⊹⊹ r₂) i₃ ⟩ 

  δ-▿₁ : ∀ {xs ys zs : RowLiteral (NormalType Δ ★)}
            {ωxs : True (ordered? xs)} 
            {ωys : True (ordered? ys)} 
            {ωzs : True (ordered? zs)}
            (F : Term Γ  (Σ (⦅ xs ⦆ ωxs) `→ τ'))
            (G : Term Γ (Σ (⦅ ys ⦆ ωys) `→ τ'))
            {l : Label}
            (M : Term Γ τ) 
            (i₁ : xs ⊆ zs) 
            (i₂ : ys ⊆ zs) 
            (i₃ : zs ⊆[ xs ⊹ ys ])
            (dsj : xs ＃ ys)
            (h : (l , τ) ∈ zs)
            (g : (l , τ) ∈ xs) →

           -------------------------------------------------
           (F ▿ G) (n-plus {ωxs = ωxs} {ωys = ωys} {ωzs} i₁ i₂ i₃ dsj) · (⟨ l ▹ M ⟩via h) —→ 
           F · (⟨ l ▹ M ⟩via g)

  δ-▿₂ : ∀ {xs ys zs : RowLiteral (NormalType Δ ★)}
            {ωxs : True (ordered? xs)} 
            {ωys : True (ordered? ys)} 
            {ωzs : True (ordered? zs)}
            (F : Term Γ  (Σ (⦅ xs ⦆ ωxs) `→ τ'))
            (G : Term Γ (Σ (⦅ ys ⦆ ωys) `→ τ'))
            {l : Label}
            (M : Term Γ τ) 
            (i₁ : xs ⊆ zs) 
            (i₂ : ys ⊆ zs) 
            (i₃ : zs ⊆[ xs ⊹ ys ])
            (dsj : xs ＃ ys)
            (h : (l , τ) ∈ zs)
            (g : (l , τ) ∈ ys) → 

           -------------------------------------------------
           ((F ▿ G) (n-plus {ωxs = ωxs} {ωys = ωys} {ωzs} i₁ i₂ i₃ dsj)) · (⟨ l ▹ M ⟩via h) —→ 
           G · (⟨ l ▹ M ⟩via g)

          
  δ-ana : ∀ {Δ : KEnv ιΔ} {κ : Kind ικ} {Γ : Env Δ ιΓ} 
            {xs : RowLiteral (NormalType Δ κ)} 
            {ω : True (ordered? xs)}
            (φ : NormalType Δ (κ `→ (★ {ι})))
            (τ : NormalType Δ (★ {ι₁})) 
            (υ : NormalType Δ κ)
            (φυ : NormalType Δ (★ {ι}))
            (e : φυ ≡ φ ·′ υ)  
            (M : Term Γ (AnaNF φ (⦅ xs ⦆ ω) τ)) 
            (l : Label) 
            (N : Term Γ φυ)
            (V : Value N)
            -- 
            (n : Evidence Γ ((l ▹ᴸ υ) ≲ ⦅ xs ⦆ ω))
            (i : (l , φυ) ∈ (φ $′ xs)) →   
            ana (⦅ xs ⦆ ω) φ τ M · (⟨ l ▹ N ⟩via i) —→  
                cast (saturate-ana φ (⦅ xs ⦆ ω) τ l υ) 
                (M ·[ (lab l) ] ·[ υ ]) ·⟨ n ⟩ · (# (lab l)) · (cast e N)

  δ-syn : 
          (φ : NormalType Δ (κ `→ ★ {ι}))
          (xs : RowLiteral (NormalType Δ κ)) 
          {ω : True (ordered? xs)} 
          (M : Term Γ (SynNF φ (⦅ xs ⦆ ω))) → 
          ------------------------------------------------
          syn (⦅ xs ⦆ ω) φ M —→ ⟨ synthesize φ xs {ω} M ⟩

  -- #NOTE[Generalized evidence in δ-ana]
  -- We don't strictly need to generalize the evidence 
  --   n : Evidence Γ ([ (l ▹′ υ) ≲ ⦅ xs ⦆ ω),
  -- but it reduces the size of the buffer in the semantic soundness proof.
  -- It feels a bit more "honest" to be more specific, and use
  --   n-incl (∈→⊆ i) : Evidence Γ [ (l ▹′ υ) ≲ ⦅ xs ⦆ ω).
  -- With how things are written, it seems to imply the particular evidence 
  -- doesn't matter! But this is true, it doesn't! All evidence is irrelevant 
  -- in the simple row theory. So we could not perform this generalization 
  -- over e.g. the scoped row theory.
  δ-ana₀ : ∀ {Δ : KEnv ιΔ} {Γ : Env Δ ιΓ} 
            {xs : RowLiteral (NormalType Δ (★ {ℓ}))} 
            {ω : True (ordered? xs)}
            (τ : NormalType Δ (★ {ι})) 
            (υ : NormalType Δ (★ {ℓ}))
            (M : Term Γ (AnaNF₀ (⦅ xs ⦆ ω) τ)) 
            (l : Label) 
            (N : Term Γ υ)
            (V : Value N)
            (i : (l , υ) ∈ xs)
            (n : Evidence Γ ((l ▹ᴸ υ) ≲ ⦅ xs ⦆ ω)) → 

            ana₀ (⦅ xs ⦆ ω) τ M · (⟨ l ▹ N ⟩via i) —→ 
            cast (saturate-ana₀ (⦅ xs ⦆ ω) τ l υ) 
               (M ·[ (lab l) ] ·[ υ ]) ·⟨ n ⟩ · (# (lab l)) · N

  δ-syn₀ : 
          
          (xs : RowLiteral (NormalType Δ (★ {ι}))) 
          {ω : True (ordered? xs)} 
          (M : Term Γ (SynNF₀ (⦅ xs ⦆ ω))) → 
          ------------------------------------------------
          syn₀ (⦅ xs ⦆ ω) M —→ ⟨ synthesize₀ xs {ω} M ⟩

  δ-cast : (M : Term Γ τ) → 
           cast refl M —→ M 


