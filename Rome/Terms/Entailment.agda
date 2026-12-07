-- #TODO[Add safe flag back once holes are filled]
-- {-# OPTIONS --safe #-}

module ROmega.Terms.Entailment where

open import ROmega.Prelude
open import ROmega.Kinds.Syntax
open import ROmega.Kinds.GVars

open import ROmega.Types.Syntax

open import ROmega.Types.Equivalence

open import ROmega.NormalTypes.Syntax
open import ROmega.NormalTypes.Renaming
open import ROmega.NormalTypes.Substitution
open import ROmega.NormalTypes.Properties.Substitution
open import ROmega.NbE.Normalization

open import ROmega.Metatheory.NbE.Consistency
open import ROmega.Metatheory.NbE.Soundness
open import ROmega.Metatheory.NbE.Stability

open import ROmega.Terms.Syntax
open import ROmega.Terms.GVars



-- --------------------------------------------------------------------------------
-- Constructive reflexivity of row inclusion

≲-refl : ∀ {ρ₁ : RowLiteral (NormalType ∅ κ)} →            
           {ω₁ : True (ordered? ρ₁)}  → 
         Evidence ∅ ((⦅ ρ₁ ⦆ ω₁) ≲ (⦅ ρ₁ ⦆ ω₁))
≲-refl = n-incl (λ x x∈xs → x∈xs) 

--------------------------------------------------------------------------------
-- Entailments in empty contexts contain only simple rows.

norm-≲ : Evidence ∅ (ρ₁ ≲ ρ₂) → 
        ∃[ xs ] Σ[ ω ∈ True (ordered? xs) ] 
        ∃[ ys ] Σ[ ωys ∈ True (ordered? ys) ] 
        (ρ₁ ≡ ⦅ xs ⦆ ω × ρ₂ ≡ ⦅ ys ⦆ ωys)

norm-· : Evidence ∅ (ρ₁ ∙ ρ₂ ~ ρ₃) → 
        ∃[ xs ] Σ[ ω ∈ True (ordered? xs) ] 
        ∃[ ys ] Σ[ ωys ∈ True (ordered? ys) ] 
        ∃[ zs ] Σ[ ωzs ∈ True (ordered? zs) ] 
        (ρ₁ ≡ ⦅ xs ⦆ ω × ρ₂ ≡ ⦅ ys ⦆ ωys × ρ₃ ≡ ⦅ zs ⦆ ωzs)
norm-≲ {ρ₁ = φ $ x} {ρ₂ = ρ₂} n = ⊥-elim (noNeutrals x)
norm-≲ {ρ₁ = ⦅ ρ ⦆ ω} {ρ₂ = φ $ x₁} n = ⊥-elim (noNeutrals x₁)
norm-≲ {ρ₁ = ⦅ ρ ⦆ ω} {ρ₂ = (ρ₂ ∖ ρ₃) {nsr}} n = ⊥-elim (noComplements nsr refl)
norm-≲ {ρ₁ = ⦅ ρ ⦆ ω} {ρ₂ = l ▹ⁿ ρ₂} n = ⊥-elim (noNeutrals l)
norm-≲ {ρ₁ = (ρ₁ ∖ ρ₃) {nsr}} {ρ₂ = ρ₂} n = ⊥-elim (noComplements nsr refl)
norm-≲ {ρ₁ = l ▹ⁿ ρ₁} {ρ₂ = ρ₂} n = ⊥-elim (noNeutrals l)
norm-≲ {ρ₁ = ⦅ xs ⦆ ω} {ρ₂ = ⦅ ys ⦆ ωys} n = xs , ω , ys , ωys , refl , refl


norm-· {ρ₁ = φ $ x} {ρ₂ = ρ₂} {ρ₃ = ρ₃} n = ⊥-elim (noNeutrals x)
norm-· {ρ₁ = (ρ₁ ∖ ρ₄) {nsr}} {ρ₂ = ρ₂} {ρ₃ = ρ₃} n = ⊥-elim (noComplements nsr refl)
norm-· {ρ₁ = l ▹ⁿ ρ₁} {ρ₂ = ρ₂} {ρ₃ = ρ₃} n = ⊥-elim (noNeutrals l)
norm-· {ρ₁ = ⦅ ρ ⦆ ω} {ρ₂ = φ $ x₁} {ρ₃ = ρ₃} n = ⊥-elim (noNeutrals x₁)
norm-· {ρ₁ = ⦅ ρ ⦆ ω} {ρ₂ = (ρ₂ ∖ ρ₄) {nsr}} {ρ₃ = ρ₃} n = ⊥-elim (noComplements nsr refl)
norm-· {ρ₁ = ⦅ ρ ⦆ ω} {ρ₂ = l ▹ⁿ ρ₂} {ρ₃ = ρ₃} n =  ⊥-elim (noNeutrals l)
norm-· {ρ₁ = ⦅ ρ ⦆ ω} {ρ₂ = ⦅ ρ₁ ⦆ ω₁} {ρ₃ = φ $ x₁} n = ⊥-elim (noNeutrals x₁)
norm-· {ρ₁ = ⦅ ρ ⦆ ω} {ρ₂ = ⦅ ρ₁ ⦆ ω₁} {ρ₃ = (ρ₃ ∖ ρ₄) {nsr}} n = ⊥-elim (noComplements nsr refl)
norm-· {ρ₁ = ⦅ ρ ⦆ ω} {ρ₂ = ⦅ ρ₁ ⦆ ω₁} {ρ₃ = l ▹ⁿ ρ₃} n = ⊥-elim (noNeutrals l)
norm-· {ρ₁ = ⦅ xs ⦆ ω} {ρ₂ = ⦅ ys ⦆ ωys} {ρ₃ = ⦅ zs ⦆ ωzs} n = xs , ω , ys , ωys , zs , ωzs , refl , refl , refl


-- --------------------------------------------------------------------------------
-- Inversion of inclusion for simple rows

≲-inv : ∀ {ρ₁ ρ₂ : RowLiteral (NormalType (∅) κ)} → 
          {ω₁ : True (ordered? ρ₁)}
          {ω₂ : True (ordered? ρ₂)} → 
         Evidence ∅ ((⦅ ρ₁ ⦆ ω₁) ≲ (⦅ ρ₂ ⦆ ω₂)) → ρ₁ ⊆ ρ₂

--------------------------------------------------------------------------------
-- Inversion of combination


·-inv :  ∀ {ρ₁ ρ₂ ρ₃ : RowLiteral (NormalType (∅) κ)}
          {ω₁ : True (ordered? ρ₁)}
          {ω₂ : True (ordered? ρ₂)} 
          {ω₃ : True (ordered? ρ₃)} → 
         Evidence ∅ (⦅ ρ₁ ⦆ ω₁ ∙ ⦅ ρ₂ ⦆ ω₂ ~ ⦅ ρ₃ ⦆ ω₃) → 
         ρ₁ ⊆ ρ₃ × 
         ρ₂ ⊆ ρ₃ × 
         (∀ x → x ∈ ρ₃ → x ∈ ρ₁ or x ∈ ρ₂)

--------------------------------------------------------------------------------
-- Lemmas about inclusion (needed to prove inversion for n-·compl rules)


∖s-mono : ∀ {Ty : Set} (ρ₂ ρ₁ : RowLiteral Ty) → 
               (ρ₂ ∖s ρ₁) ⊆ ρ₂ 
∖s-mono [] ρ₁ = λ { i () }
∖s-mono ((l , τ) ∷ ρ₂) ρ₁ with l ∈L? ρ₁ 
... | yes p = λ { x i → there (∖s-mono ρ₂ ρ₁ x i)} 
... | no  q = λ { (.l , .τ) (here refl) → here refl ; x (there i) → there (∖s-mono ρ₂ ρ₁ x i) }

open IsStrictPartialOrder (SPO) using (asym)

labelsIdentifyTypes : ∀ {Ty : Set} {ρ : RowLiteral Ty} → 
                 {ω : Ordered ρ} → 
                 {l : Label} {τ τ' : Ty} → 
                 (l , τ) ∈ ρ → (l , τ') ∈ ρ → 
                 τ ≡ τ'
labelsIdentifyTypes {ρ = ρ} {ω} {l} {τ} {τ'} (here refl) (here refl) = refl
labelsIdentifyTypes {ρ = ρ} {l<l , ω} {l} (here refl) (there (here refl)) = ⊥-elim (asym {l} {l} l<l l<l)
labelsIdentifyTypes {ρ = (l , τ) ∷ (l₃ , τ₃) ∷ xs} {ω} {l} {τ} {τ'} (here refl) (there (there {l₃ , τ₃} {xs} τ'∈ρ)) = 
  labelsIdentifyTypes {ω = ordered-swap (ω .fst) (ω .snd)} (here refl) (there τ'∈ρ)
labelsIdentifyTypes {ρ = ρ} {l<l , ω} {l} {τ} {τ'} (there (here refl)) (here refl) = ⊥-elim (asym {l} {l} l<l l<l)
labelsIdentifyTypes {ρ = ((l , τ') ∷ (l'' , τ'') ∷ xs)} {ω} {l} {τ} {τ'} (there (there τ∈ρ)) (here refl) = 
  sym (labelsIdentifyTypes {ω = ordered-swap (ω .fst) (ω .snd)} (here refl) (there τ∈ρ))  
labelsIdentifyTypes {ρ = (l₁ , τ₁) ∷ xs} {ω} {l} {τ} {τ'} (there τ∈ρ) (there τ'∈ρ) = labelsIdentifyTypes {ω = ordered-cons ω} τ∈ρ τ'∈ρ

∈L⇒∈ : ∀ {Ty : Set} {l : Label} {ρ : RowLiteral Ty} →  
        l ∈L ρ → Σ[ τ ∈ Ty ]((l , τ) ∈ ρ)
∈L⇒∈ (Here {τ = τ}) = τ , (here refl)
∈L⇒∈ (There Inn) = ∈L⇒∈ Inn .fst , there (∈L⇒∈ Inn .snd)

InComplement : ∀ {Ty : Set} {l : Label} {τ : Ty} {ρ₁ ρ₂ : RowLiteral Ty} →  
           ¬ (l ∈L ρ₁) → (l , τ) ∈ ρ₂ → (l , τ) ∈ (ρ₂ ∖s ρ₁)
InComplement {l = l} {τ} {ρ₁} {ρ₂} ¬∈ρ₁ (here refl) with l ∈L? ρ₁
... | yes p = ⊥-elim (¬∈ρ₁ p)
... | no  q = here refl
InComplement {l = l} {τ} {ρ₁} {ρ₂} ¬∈ρ₁ (there {(l' , τ')} {xs} ∈ρ₂) with l' ∈L? ρ₁ 
... | yes p = InComplement ¬∈ρ₁ ∈ρ₂
... | no  q = there (InComplement ¬∈ρ₁ ∈ρ₂)

∖s-mono-orᵣ : ∀ {Ty : Set} (ρ₂ ρ₁ : RowLiteral Ty)
               {ω₂ : Ordered ρ₂} → 
               ρ₁ ⊆ ρ₂ → 
               ρ₂ ⊆[ ρ₁ ⊹ (ρ₂ ∖s ρ₁) ]

∖s-mono-orᵣ ρ₂ ρ₁ i (l , τ) (here refl)           with l ∈L? ρ₁ 
∖s-mono-orᵣ ρ₂ ρ₁ i (l , τ) (here refl)    | yes p with ∈L⇒∈ p
∖s-mono-orᵣ ((l , τ) ∷ ρ₂) ρ₁ {ω₂ = ω₂} i (l , τ) (here refl)    | yes p | τ' , τ'∈ 
  rewrite labelsIdentifyTypes {ω = ω₂} (here refl) (i (l , τ') τ'∈) = left τ'∈
∖s-mono-orᵣ ρ₂ ρ₁ i (l , τ) (here refl)    | no p with l ∈L? ρ₁ 
... | yes q = ⊥-elim (p q) 
... | no q = right (here refl)
∖s-mono-orᵣ ((l₂ , τ₂) ∷ ρ₂) ρ₁ {ω₂ = ω₂} i (l , τ) (there w) with l ∈L? ρ₁ | l₂ ∈L? ρ₁ 
... | no  p | yes q  = right (InComplement p w)
... | no  p | no  q  = right (there (InComplement p w))
... | yes p | _ with ∈L⇒∈ p 
... | τ' , τ'∈ with labelsIdentifyTypes {ω = ω₂} (there w) (i (l , τ') τ'∈) 
... | refl = left τ'∈

∖s-mono-orₗ : ∀ {Ty : Set} (ρ₂ ρ₁ : RowLiteral Ty) → 
                {ω₂ : Ordered ρ₂} → 
               ρ₁ ⊆ ρ₂ → 
               ρ₂ ⊆[ (ρ₂ ∖s ρ₁) ⊹ ρ₁ ]
∖s-mono-orₗ ρ₂ ρ₁ i (l , τ) (here refl)           with l ∈L? ρ₁ 
∖s-mono-orₗ ρ₂ ρ₁ i (l , τ) (here refl)    | yes p with ∈L⇒∈ p
∖s-mono-orₗ ((l , τ) ∷ ρ₂) ρ₁ {ω₂ = ω₂} i (l , τ) (here refl)    | yes p | τ' , τ'∈ 
  rewrite labelsIdentifyTypes {ω = ω₂} (here refl) (i (l , τ') τ'∈) = right τ'∈
∖s-mono-orₗ ρ₂ ρ₁ i (l , τ) (here refl)    | no p with l ∈L? ρ₁ 
... | yes q = ⊥-elim (p q) 
... | no q = left (here refl)
∖s-mono-orₗ ((l₂ , τ₂) ∷ ρ₂) ρ₁ {ω₂ = ω₂} i (l , τ) (there w) with l ∈L? ρ₁ | l₂ ∈L? ρ₁ 
... | no  p | yes q  = left (InComplement p w)
... | no  p | no  q  = left (there (InComplement p w))
... | yes p | _ with ∈L⇒∈ p 
... | τ' , τ'∈ with labelsIdentifyTypes {ω = ω₂} (there w) (i (l , τ') τ'∈) 
... | refl = right τ'∈

--------------------------------------------------------------------------------
-- Disjointedness and complements

disjoint-∖s : ∀ {Ty : Set} (ys xs : RowLiteral Ty) → xs ＃ (ys ∖s xs)
disjoint-∖s ((l' , τ') ∷ ys) xs l l∈xs l∈ys∖xs with l ≟ l' 
... | yes refl with l' ∈L? xs
...   | yes p  = disjoint-∖s ys xs  l' l∈xs l∈ys∖xs 
...   | no  p  = p l∈xs
disjoint-∖s {Ty = Ty} ((l' , τ') ∷ ys) xs l l∈xs l∈ys∖xs | no  p with l' ∈L? xs 
... | yes q = disjoint-∖s ys xs  l l∈xs l∈ys∖xs
... | no  q = disjoint-∖s ys xs  l l∈xs (mustBeThere l∈ys∖xs p)
  where
    mustBeThere : ∀ {l l' : Label} → {τ' : Ty} → {xs : RowLiteral Ty}  → 
            l ∈L (l' , τ') ∷ xs → ¬ (l ≡ l') → l ∈L xs
    mustBeThere Here l≠l' = ⊥-elim (l≠l' refl) 
    mustBeThere (There inn) l≠l' = inn      

-- --------------------------------------------------------------------------------
-- Definitions

≲-inv (n-incl i) = i
≲-inv n-refl = λ x x∈xs → x∈xs 
≲-inv (_n-⨾_ {ρ₂ = φ $ x} e₁ e₂) = ⊥-elim (noNeutrals x)
≲-inv (_n-⨾_ {ρ₂ = ⦅ ρ₂ ⦆ _} e₁ e₂) = (≲-inv e₁) ○ (≲-inv e₂)
≲-inv (_n-⨾_ {ρ₂ = ρ₂@((ρ ∖ ρ') {nsr})} e₁ e₂) = ⊥-elim (noComplements nsr refl)
≲-inv (_n-⨾_ {ρ₂ = l ▹ⁿ c} e₁ e₂) = ⊥-elim (noNeutrals l) 
≲-inv (n-plusL≲ {ρ₂ = φ $ x} e) = ⊥-elim (noNeutrals x)
≲-inv (n-plusL≲ {ρ₂ = (c ∖ c₁) {nsr}} e) = ⊥-elim (noComplements nsr refl)
≲-inv (n-plusL≲ {ρ₂ = l ▹ⁿ c} e) = ⊥-elim (noNeutrals l)
≲-inv (n-plusL≲ {ρ₂ = ⦅ ρ₂ ⦆ _} e) with ·-inv e 
... | (i₁ , i₂ , i₃) = i₁
≲-inv (n-plusR≲ {ρ₁ = φ $ x} e) = ⊥-elim (noNeutrals x)
≲-inv (n-plusR≲ {ρ₁ = ⦅ ρ₂ ⦆ _} e) with ·-inv e 
... | (i₁ , i₂ , i₃) = i₂
≲-inv (n-plusR≲ {ρ₁ = (c ∖ c₁) {nsr}} e) = ⊥-elim (noComplements nsr refl)
≲-inv (n-plusR≲ {ρ₁ = l ▹ⁿ c} e) = ⊥-elim (noNeutrals l)
≲-inv (n-map≲ {ρ₁ = ⦅ xs ⦆ _} {⦅ ys ⦆ _} {F} e refl refl) rewrite 
  sym (stability-map F xs) | sym (stability-map F ys) = ⊆-map (map₂ (F ·′_)) (≲-inv e) 

≲-inv (n-map≲ {ρ₁ = φ $ x₃} {ρ₂} c x₁ x₂) = ⊥-elim (noNeutrals x₃)
≲-inv (n-map≲ {ρ₁ = ⦅ ρ ⦆ ω} {φ $ x₃} c x₁ x₂) = ⊥-elim (noNeutrals x₃)
≲-inv (n-map≲ {ρ₁ = ⦅ ρ ⦆ ω} {(ρ₂ ∖ ρ₃) {nsr}} c x₁ x₂) = ⊥-elim (noComplements nsr refl)
≲-inv (n-map≲ {ρ₁ = ⦅ ρ ⦆ ω} {l ▹ⁿ ρ₂} c x₁ x₂) = ⊥-elim (noNeutrals l)
≲-inv (n-map≲ {ρ₁ = (ρ₁ ∖ ρ₃) {nsr}} {ρ₂} c x₁ x₂) = ⊥-elim (noComplements nsr refl)
≲-inv (n-map≲ {ρ₁ = l ▹ⁿ ρ₁} {ρ₂} c x₁ x₂) = ⊥-elim (noNeutrals l)

≲-inv (cast refl n) = ≲-inv n

·-inv (n-plus ρ₁⊆ρ₃ ρ₂⊆ρ₃ ρ₃⊆ dsj) = ρ₁⊆ρ₃ , (ρ₂⊆ρ₃ , ρ₃⊆)
·-inv n-emptyR = refl-⊆ , (λ { x () }) , (λ x x∈ρ₁ → left x∈ρ₁)
·-inv n-emptyL = (λ { x () }) , refl-⊆ , (λ x x∈ → right x∈)
·-inv (n-map· {ρ₁ = ⦅ x₃ ⦆ _} {⦅ x₄ ⦆ _} {⦅ x₅ ⦆ _} {F} e refl refl refl) with ·-inv e
... | i₁ , i₂ , i₃ rewrite 
    sym (stability-map F x₃) 
  | sym (stability-map F x₄)
  | sym (stability-map F x₅) =  ⊆-map (map₂ (F ·′_)) i₁ , (⊆-map (map₂ (F ·′_)) i₂) , ⊆-map-or (map₂ (F ·′_)) i₃
·-inv (n-map· {ρ₁ = φ $ x₄} {ρ₂} {ρ₃} en x₁ x₂ x₃) = ⊥-elim (noNeutrals x₄)
·-inv (n-map· {ρ₁ = ⦅ ρ ⦆ ω} {φ $ x₄} {_} en x₁ x₂ x₃) = ⊥-elim (noNeutrals x₄)
·-inv (n-map· {ρ₁ = ⦅ ρ ⦆ ω} {⦅ ρ₁ ⦆ ω₁} {φ $ x₄} en x₁ x₂ x₃) = ⊥-elim (noNeutrals x₄)
·-inv (n-map· {ρ₁ = ⦅ ρ ⦆ ω} {⦅ ρ₁ ⦆ ω₁} {(ρ₃ ∖ ρ₄) {nsr}} en x₁ x₂ x₃) = ⊥-elim (noComplements nsr refl)
·-inv (n-map· {ρ₁ = ⦅ ρ ⦆ ω} {⦅ ρ₁ ⦆ ω₁} {l ▹ⁿ ρ₃} en x₁ x₂ x₃) = ⊥-elim (noNeutrals l)
·-inv (n-map· {ρ₁ = ⦅ ρ ⦆ ω} {(ρ₂ ∖ ρ₄) {nsr}} {ρ₃} en x₁ x₂ x₃) = ⊥-elim (noComplements nsr refl) 
·-inv (n-map· {ρ₁ = ⦅ ρ ⦆ ω} {l ▹ⁿ ρ₂} {ρ₃} en x₁ x₂ x₃) = ⊥-elim (noNeutrals l)
·-inv (n-map· {ρ₁ = (ρ₁ ∖ ρ₄) {nsr}} {ρ₂} {ρ₃} en x₁ x₂ x₃) = ⊥-elim (noComplements nsr refl) 
·-inv (n-map· {ρ₁ = l ▹ⁿ ρ₁} {ρ₂} {ρ₃} en x₁ x₂ x₃) = ⊥-elim (noNeutrals l)
·-inv (n-complR en) with  ≲-inv en
·-inv {ρ₁ = ρ₁} {ρ₃ = ρ₃} {ω₃ = ω₃} (n-complR en) | ih = 
  ih , ∖s-mono ρ₃ ρ₁ , ∖s-mono-orᵣ ρ₃ ρ₁ {ω₂ = toWitness ω₃} ih 
·-inv {ρ₁ = ρ₁} {ρ₂} {ρ₃} {ω₃ = ω₃} (n-complL en) with ≲-inv en 
... | ih = ∖s-mono ρ₃ ρ₂ , ih , ∖s-mono-orₗ ρ₃ ρ₂ {ω₂ = toWitness ω₃} ih 
·-inv (cast refl n) = ·-inv n
