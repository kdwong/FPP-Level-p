import ClassicalFPP.SectionFiveQuaternionicFactorRegular
import ClassicalFPP.ProductCompactPositiveRoots

/-! The standard positive compact algebra of the original quaternionic Cartan pair. -/

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "H" => minusculeCartan (I := Fin p)
local notation "J" => minusculeCartan (I := Fin q)
local notation "T" => originalQuaternionicCompactCartan p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The positive compact root algebra of the original quaternionic Cartan
is the inverse image of the two standard symplectic positive root algebras. -/
theorem originalQuaternionicStandardPositiveSubalgebra :
    (positiveRootSubalgebra T
      (originalQuaternionicStandardPositiveElement p q)).toSubmodule =
      ((positiveRootSubalgebra H (minusculeStandardPositiveElement p)).toSubmodule.prod
        (positiveRootSubalgebra J (minusculeStandardPositiveElement q)).toSubmodule).comap
          (originalQuaternionicCompactLieEquiv p q).toLinearEquiv.toLinearMap := by
  let F := originalQuaternionicCompactCartanEquiv p q
  let W := originalQuaternionicCompactWeightEquiv p q
  have he (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) :
      W (α, β) (F.symm (minusculeStandardPositiveElement p,
        minusculeStandardPositiveElement q)) =
        α (minusculeStandardPositiveElement p) +
          β (minusculeStandardPositiveElement q) := by
    change α (F (F.symm _)).1 + β (F (F.symm _)).2 = _
    rw [F.apply_symm_apply]
  exact positiveRootSubalgebra_parts _ H J
    (originalQuaternionicCompactLieEquiv p q).toLinearEquiv W
    (originalQuaternionicStandardPositiveElement p q)
    (minusculeStandardPositiveElement p) (minusculeStandardPositiveElement q)
    he (originalQuaternionicCompactRootSpace_iff p q)

/-- In positive ranks the two factors of the original positive compact
algebra are precisely the standard symplectic positive algebras. -/
theorem originalQuaternionicStandardPositiveSubalgebra_succ (m n : ℕ) :
    (positiveRootSubalgebra (originalQuaternionicCompactCartan (m + 1) (n + 1))
      (originalQuaternionicStandardPositiveElement (m + 1) (n + 1))).toSubmodule =
      ((minusculePositiveAlgebra m).toSubmodule.prod
        (minusculePositiveAlgebra n).toSubmodule).comap
          (originalQuaternionicCompactLieEquiv (m + 1) (n + 1)).toLinearEquiv.toLinearMap := by
  rw [chosenMinusculeStandardPositiveElement_positiveAlgebra m,
    chosenMinusculeStandardPositiveElement_positiveAlgebra n]
  exact originalQuaternionicStandardPositiveSubalgebra (m + 1) (n + 1)

end ClassicalFPP.SectionFive
