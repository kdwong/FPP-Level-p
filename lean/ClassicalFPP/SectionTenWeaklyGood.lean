import ClassicalFPP.SectionTenParameter

/-! The weakly good realization for a fixed graded parabolic and its inverse image. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open LieAlgebra
namespace ClassicalFPP.SectionTen.ParabolicData

variable {K L K' L' g : Type} [Group K] [Group L] [Group K'] [Group L']
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {H' : HarishChandraPair K' g} {J' : HarishChandraPair L' g}
  {r : J.CompactMap H} {s : J'.CompactMap H'} {p : H'.CompactMap H}
  {q : J'.CompactMap J} (D : ParabolicData g)

/-- Stability under the specified compact Levi, including equivariance of the projection. -/
structure Stable (J : HarishChandraPair L g) : Prop where
  parabolic : J.Stable D.q
  levi : J.Stable D.l
  equivariant (k : L) (x : D.q) : D.π (parabolic.adjoint k x) = levi.adjoint k (D.π x)

variable {D}

abbrev Stable.projection (a : D.Stable J) : a.parabolic.Projection a.levi :=
  ⟨D.le,D.π,D.retraction,a.equivariant⟩

/-- A simple Harish–Chandra inducing datum in the prescribed degree, with
the weakly good inequalities imposed on the given Levi parameter. -/
def Realizes (a : D.Stable J) (r : J.CompactMap H) (X : GK.{0} H) : Prop :=
  ∃ (Y : HC.{0} a.levi.pair) (ξ : Module.Dual ℂ D.C.h), Simple Y ∧
    D.HasParameter Y.obj.lieAction ξ ∧ D.WeaklyGood ξ ∧
    Nonempty (X ≅ (r.rightCohomologicalInduction a.projection D.degree).obj Y.obj)

/-- Weakly good realizations, with the same infinitesimal character on
the Levi, ascend and descend. The parameter may lie on any number of walls. -/
theorem realizes_iff (a : D.Stable J) (b : D.Stable J') (w : CoverSquare r s p q)
    (X : GK.{0} H) [Simple X] :
    Realizes b s (p.restrict.obj X) ↔ Realizes a r X := by
  have e : a.projection.π = b.projection.π := rfl
  let c := w.levi.stable a.levi b.levi
  constructor
  · rintro ⟨Y,ξ,hy,hχ,hg,⟨i⟩⟩
    obtain ⟨Z,hz,⟨j⟩,hj⟩ := w.descend e D.degree X Y i
    exact ⟨Z,ξ,hz,D.parameter_of_mono j.hom hχ,hg,hj⟩
  rintro ⟨Y,ξ,hy,hχ,hg,hi⟩
  exact ⟨c.liftHC Y,ξ,(c.simple_liftHC Y).mpr hy,hχ,hg,(w.induced_iff e D.degree X Y.obj).mpr hi⟩

end ClassicalFPP.SectionTen.ParabolicData
