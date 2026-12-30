import ClassicalFPP.SectionTenSubgroup

/-! The induced homomorphism on the stabilizers of a common grading. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen
set_option maxHeartbeats 900000

variable {K L K' L' g : Type} [Group K] [Group L] [Group K'] [Group L']
  [LieRing g] [LieAlgebra ℂ g] {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {H' : HarishChandraPair K' g} {J' : HarishChandraPair L' g}
  {r : J.CompactMap H} {s : J'.CompactMap H'} {p : H'.CompactMap H}

namespace Stabilizer
variable {v : g} (a : Stabilizer r v) (b : Stabilizer s v) (p : H'.CompactMap H)

include a b in
theorem exists_map : ∃ q : J'.CompactMap J,
    (∀ x, p.hom (s.hom x) = r.hom (q.hom x)) ∧
    ∀ D, p.tangent (s.tangent D) = r.tangent (q.tangent D) := by
  obtain ⟨f, hf⟩ := a.coordinate b p
  have he (x : H.group.Coord) : f (r.coordinate x) = s.coordinate (p.coordinate x) :=
    DFunLike.congr_fun hf x
  choose h hh using a.lift_point b p
  let u : L' →* L :=
    { toFun := h
      map_one' := a.injective (by rw [hh, map_one, map_one, map_one])
      map_mul' := fun x y ↦ a.injective (by rw [hh, map_mul, map_mul, map_mul, hh, hh]) }
  have hu (x : L') : r.hom (u x) = p.hom (s.hom x) := hh x
  let d := coordinateTangentMap f
  have hd (D : J'.group.Lie) :
      (J'.group.tangent D).comp f.toCoalgHom.toLinearMap = J.group.tangent (d D) :=
    (coordinateTangentMap_functional f D).symm
  have ht (D : J'.group.Lie) : p.tangent (s.tangent D) = r.tangent (d D) := by
    apply tangentFunctional_injective
    change H.group.tangent _ = H.group.tangent _
    rw [← p.differential, ← r.differential, ← s.differential, ← hd]
    exact LinearMap.ext fun x ↦ congrArg (J'.group.tangent D) (he x).symm
  refine ⟨{ hom := u, coordinate := f, tangent := d, differential := hd
            pullback := ?_, embedding := ?_, adjoint := ?_ }, fun x ↦ (hu x).symm, ht⟩
  · intro x
    apply AlgHom.ext
    intro b
    obtain ⟨y,rfl⟩ := a.quotient b
    change J'.group.point x (f (r.coordinate y)) = J.group.point (u x) (r.coordinate y)
    rw [he, eval_pull, eval_pull, eval_pull, hu]
  · apply LieHom.ext
    intro D
    change J'.embedding D = J.embedding (d D)
    rw [s.embedding, p.embedding, r.embedding]
    exact congrArg H.embedding (ht D)
  intro x
  rw [s.adjoint, p.adjoint, r.adjoint, hu]

include a b in
theorem map_surjective (c : CentralQuotient p) (q : J'.CompactMap J)
    (e : ∀ x, p.hom (s.hom x) = r.hom (q.hom x)) :
    Function.Surjective q.hom := by
  intro y
  obtain ⟨x,hx⟩ := c.surjective (r.hom y)
  have h : H'.adjoint x v = v := by
    rw [p.adjoint,hx]
    exact (a.points _).mp ⟨y,rfl⟩
  obtain ⟨z,rfl⟩ := (b.points _).mpr h
  exact ⟨z, a.injective ((e z).symm.trans hx)⟩

include a b in
theorem tangent_surjective (c : CentralQuotient p) (q : J'.CompactMap J)
    (e : ∀ D, p.tangent (s.tangent D) = r.tangent (q.tangent D)) :
    Function.Surjective q.tangent := by
  intro Y
  obtain ⟨X,hX⟩ := c.tangent (r.tangent Y)
  have h : ⁅H'.embedding X,v⁆ = 0 := by
    rw [p.embedding, LieHom.comp_apply,hX]
    exact (a.tangent _).mp ⟨Y,rfl⟩
  obtain ⟨Z,rfl⟩ := (b.tangent _).mpr h
  exact ⟨Z, tangent_injective r ((e Z).symm.trans hX)⟩

include a b in
theorem lift_kernel (q : J'.CompactMap J) (e : ∀ x, p.hom (s.hom x) = r.hom (q.hom x))
    (z : p.hom.ker) : ∃ y : q.hom.ker, s.hom y.val = z.val := by
  have h : H'.adjoint z.val v = v := by
    rw [p.adjoint, show p.hom z.val = 1 from z.property, map_one]
    rfl
  obtain ⟨y,hy⟩ := (b.points _).mpr h
  refine ⟨⟨y,?_⟩,hy⟩
  change q.hom y = 1
  apply a.injective
  rw [← e, hy, map_one]
  exact z.property

end Stabilizer
end ClassicalFPP.SectionTen
