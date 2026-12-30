import ClassicalFPP.SectionTenLie

/-! The determinant on the common nilradical. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen
open RationalComodule

variable {L L' g : Type} [Group L] [Group L'] [LieRing g] [LieAlgebra ℂ g]
  {J : HarishChandraPair L g} {J' : HarishChandraPair L' g}
  {U V : LieSubalgebra ℂ g} {h : J.Stable U} {h' : J'.Stable U}
  {l : J.Stable V} {l' : J'.Stable V}
  (q : J'.CompactMap J) {d : h.Projection l} {d' : h'.Projection l'} (e : d.π = d'.π)

/-- Both kernels are the same Lie ideal of U. -/
def radicalEquiv (e : d.π = d'.π) : d.radical.V ≃ₗ[ℂ] d'.radical.V where
  toFun v := d'.ofKernel (d.radicalInclusion v) (by rw [← e]; exact d.radicalInclusion_mem v)
  invFun v := d.ofKernel (d'.radicalInclusion v) (by rw [e]; exact d'.radicalInclusion_mem v)
  left_inv _ := d.radicalInclusion_injective rfl
  right_inv _ := d'.radicalInclusion_injective rfl
  map_add' _ _ := d'.radicalInclusion_injective rfl
  map_smul' _ _ := d'.radicalInclusion_injective rfl

theorem radical_lie (x : V) :
    (radicalEquiv e).conj (d.radical.lieAction x) = d'.radical.lieAction x := by
  apply LinearMap.ext
  intro v
  apply d'.radicalInclusion_injective
  change d.radicalInclusion (d.radical.lieAction x ((radicalEquiv e).symm v)) = _
  rw [d.radicalInclusion_lie, d'.radicalInclusion_lie]
  rfl

theorem radical_compact (k : L') :
    (radicalEquiv e).conj (d.radical.compactAction (q.hom k)) = d'.radical.compactAction k := by
  apply LinearMap.ext
  intro v
  apply d'.radicalInclusion_injective
  change d.radicalInclusion (d.radical.compactAction (q.hom k) ((radicalEquiv e).symm v)) = _
  rw [d.radicalInclusion_compact, d'.radicalInclusion_compact]
  apply Subtype.ext
  exact LinearMap.congr_fun (q.adjoint k).symm (d'.radicalInclusion v).val

include e in
theorem radical_trace (x : V) :
    LinearMap.trace ℂ d.radical.V (d.radical.lieAction x) =
    LinearMap.trace ℂ d'.radical.V (d'.radical.lieAction x) :=
  (LinearMap.trace_conj' _ (radicalEquiv e)).symm.trans
    (congrArg (LinearMap.trace ℂ d'.radical.V) (radical_lie e x))

include e in
theorem radical_det (k : L') :
    l.pair.group.point (q.hom k) (GKCoordinates.determinantCoefficient d.radical.coaction) =
    l'.pair.group.point k (GKCoordinates.determinantCoefficient d'.radical.coaction) := by
  have he : (radicalEquiv e).conj (atPoint (l.pair.group.point (q.hom k)) d.radical.coaction) =
      atPoint (l'.pair.group.point k) d'.radical.coaction := by
    have ha := LinearMap.ext (d.radical_evaluation (q.hom k))
    have hb := LinearMap.ext (d'.radical_evaluation k)
    rw [ha, hb]
    exact radical_compact q e k
  exact (det_atPoint _ d.radical.coaction).symm.trans
    ((LinearMap.det_conj _ (radicalEquiv e)).symm.trans
      ((congrArg (fun a : Module.End ℂ d'.radical.V ↦ a.det) he).trans
        (det_atPoint _ d'.radical.coaction)))

end ClassicalFPP.SectionTen
