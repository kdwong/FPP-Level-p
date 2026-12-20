import ClassicalFPP.CompactInductionMaps

/-!
# Equivalences of compact induction under equivalent inducing representations

An equivalence of inducing representations acts pointwise on compactly
induced sections. Its inverse acts pointwise as well, and both preserve the
smooth locally finite parts.
-/

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactSections

variable {C K E H V W : Type*} [Group C] [Group K] [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private local instance inducedPartAddCommGroup (i : C →* K)
    (ρ : Representation ℂ C V) :
    AddCommGroup (smoothLocallyFinitePart I (coind i ρ)).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- A coefficient equivalence induces an equivalence of the smooth compact
realizations, given by postcomposition at every compact point. -/
def compactInducedCoefficientEquiv (i : C →* K)
    {ρ : Representation ℂ C V} {τ : Representation ℂ C W}
    (a : Representation.Equiv ρ τ) :
    Representation.Equiv
      (smoothLocallyFinitePart I (coind i ρ)).toRepresentation
      (smoothLocallyFinitePart I (coind i τ)).toRepresentation := by
  let F := compactInducedMap (I := I) i ρ τ a.toIntertwiningMap
  let G := compactInducedMap (I := I) i τ ρ a.symm.toIntertwiningMap
  have hleft (f : (smoothLocallyFinitePart I (coind i ρ)).toSubmodule) :
      G (F f) = f := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact a.symm_apply_apply (f.val.val k)
  have hright (f : (smoothLocallyFinitePart I (coind i τ)).toSubmodule) :
      F (G f) = f := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact a.apply_symm_apply (f.val.val k)
  exact F.ofBijective ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩

/-- The induced equivalence acts on each section by the original coefficient
equivalence. -/
theorem compactInducedCoefficientEquiv_apply (i : C →* K)
    {ρ : Representation ℂ C V} {τ : Representation ℂ C W}
    (a : Representation.Equiv ρ τ)
    (f : (smoothLocallyFinitePart I (coind i ρ)).toSubmodule) (k : K) :
    ((compactInducedCoefficientEquiv (I := I) i a) f).val.val k =
      a (f.val.val k) := rfl

end ClassicalFPP.CompactSections
