--------------------------------------------------------------------------------
-- Type-check All modules

module Rome.All where 

--------------------------------------------------------------------------------
-- ./

open import Rome.Kinds public
open import Rome.Metatheory public
open import Rome.NbE public
open import Rome.NormalTypes public
open import Rome.Prelude public
open import Rome.Terms public
open import Rome.Types public
open import Rome.README public

--------------------------------------------------------------------------------
-- ./Kinds:

open import Rome.Kinds.GVars public
open import Rome.Kinds.Properties public
open import Rome.Kinds.Syntax public

----------------------------------------
-- ./Kinds/Properties:

open import Rome.Kinds.Properties.Decidability public

--------------------------------------------------------------------------------
-- ./Metatheory:

open import Rome.Metatheory.Canonicity public
open import Rome.Metatheory.Completeness public
open import Rome.Metatheory.Consistency public
open import Rome.Metatheory.Decidability public
open import Rome.Metatheory.Normalization public
open import Rome.Metatheory.Progress public
open import Rome.Metatheory.Soundness public
open import Rome.Metatheory.Stability public

----------------------------------------
-- ./Metatheory/Consistency:

open import Rome.Metatheory.Consistency.Relation public

----------------------------------------
-- ./Metatheory/Soundness:

open import Rome.Metatheory.Soundness.Commutativity public
open import Rome.Metatheory.Soundness.Congruence public
open import Rome.Metatheory.Soundness.Relation public

--------------------------------------------------------------------------------
-- ./NbE:

open import Rome.NbE.Normalization public
open import Rome.NbE.Renaming public
open import Rome.NbE.Syntax public

--------------------------------------------------------------------------------
-- ./NormalTypes:

open import Rome.NormalTypes.Properties public
open import Rome.NormalTypes.Renaming public
open import Rome.NormalTypes.Substitution public
open import Rome.NormalTypes.SynAna public
open import Rome.NormalTypes.Syntax public

----------------------------------------
-- ./NormalTypes/Properties:

open import Rome.NormalTypes.Properties.Decidability
open import Rome.NormalTypes.Properties.Renaming
open import Rome.NormalTypes.Properties.Substitution

--------------------------------------------------------------------------------
-- ./Prelude:

open import Rome.Prelude.Base public
open import Rome.Prelude.Containment public
open import Rome.Prelude.Groupoids public
open import Rome.Prelude.Homotopies public
open import Rome.Prelude.RowSyntax public

----------------------------------------
-- ./Prelude/GVars:

open import Rome.Prelude.GVars.Levels public
open import Rome.Prelude.GVars.Sets public

--------------------------------------------------------------------------------
-- ./Semantics:

open import Rome.Semantics.Reduction public

--------------------------------------------------------------------------------
-- ./Terms:

open import Rome.Terms.Entailment public
open import Rome.Terms.GVars public
open import Rome.Terms.Renaming public
open import Rome.Terms.Substitution public
open import Rome.Terms.Syntax public

--------------------------------------------------------------------------------
-- ./Types:

open import Rome.Types.Derivable public
open import Rome.Types.Equivalence public
open import Rome.Types.Properties public
open import Rome.Types.Renaming public
open import Rome.Types.Substitution public
open import Rome.Types.Syntax public

----------------------------------------
-- ./Types/Properties:

open import Rome.Types.Properties.Equivalence public
open import Rome.Types.Properties.Renaming public
open import Rome.Types.Properties.Substitution public
