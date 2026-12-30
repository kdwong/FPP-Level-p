import ClassicalFPP.SectionTenStabilizerMap

/-! Invariants of a finite central kernel on a closed stabilizer. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen
set_option maxHeartbeats 900000

variable {K L K' L' g : Type} [Group K] [Group L] [Group K'] [Group L']
  [LieRing g] [LieAlgebra ℂ g] {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {H' : HarishChandraPair K' g} {J' : HarishChandraPair L' g}
  {r : J.CompactMap H} {s : J'.CompactMap H'} {p : H'.CompactMap H}

namespace CentralQuotient
variable (c : CentralQuotient p)

include c in
/-- The mean of a regular function over a finite kernel coset is regular
on the quotient. -/
theorem mean_regular (f : H'.group.Coord) [Fintype p.hom.ker] :
    ∃ a, ∀ x : K', H.group.point (p.hom x) a = (Fintype.card p.hom.ker : ℂ)⁻¹ •
        ∑ z : p.hom.ker, H'.group.point (x * z.val) f := by
  let t (z : p.hom.ker) := TensorProduct.rid ℂ H'.group.Coord
    ((H'.group.point z.val).toLinearMap.lTensor _ (Coalgebra.comul f))
  let b := (Fintype.card p.hom.ker : ℂ)⁻¹ • ∑ z : p.hom.ker, t z
  have hb (x : K') : H'.group.point x b = (Fintype.card p.hom.ker : ℂ)⁻¹ •
      ∑ z : p.hom.ker, H'.group.point (x * z.val) f := by
    simp only [b, map_smul, map_sum, H'.group.point_mul, t]
  have hi (x : K') (z : p.hom.ker) :
      H'.group.point (x * z.val) b = H'.group.point x b := by
    rw [hb,hb]
    congr 1
    simp only [mul_assoc]
    exact Equiv.sum_comp (Equiv.mulLeft z) (fun y : p.hom.ker ↦ H'.group.point (x * y.val) f)
  obtain ⟨a,ha⟩ := c.functions b hi
  refine ⟨a, fun x ↦ ?_⟩
  rw [← eval_pull, ha, hb]

include c in
/-- Every regular function has a regular average. At a point on whose
kernel coset it is constant, the average retains the original value. -/
theorem average_regular (f : H'.group.Coord) :
    ∃ a, ∀ x : K', (∀ z : p.hom.ker, H'.group.point (x * z.val) f = H'.group.point x f) →
      H.group.point (p.hom x) a = H'.group.point x f := by
  let _ := c.finite
  let _ := Fintype.ofFinite p.hom.ker
  obtain ⟨a,ha⟩ := c.mean_regular f
  have hn : (Fintype.card p.hom.ker : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨a, fun x hx ↦ ?_⟩
  rw [ha]
  simp only [hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hn]

end CentralQuotient

namespace Stabilizer
variable {v : g} (a : Stabilizer r v) (b : Stabilizer s v)
  (c : CentralQuotient p) (q : J'.CompactMap J)
  (e : ∀ x, p.hom (s.hom x) = r.hom (q.hom x))

include a b c e in
theorem functions (f : J'.group.Coord)
    (h : ∀ (x : L') (y : q.hom.ker), J'.group.point (x * y.val) f = J'.group.point x f) :
    ∃ u, q.coordinate u = f := by
  obtain ⟨F,rfl⟩ := b.quotient f
  obtain ⟨u,hu⟩ := c.average_regular F
  refine ⟨r.coordinate u, J'.group.separates (fun x ↦ ?_)⟩
  rw [eval_pull, eval_pull, ← e, eval_pull]
  apply hu
  intro z
  obtain ⟨y,hy⟩ := a.lift_kernel b p q e z
  rw [← hy, ← map_mul]
  exact (eval_pull s _ F).symm.trans ((h x y).trans (eval_pull s _ F))

include a b c in
/-- The stabilizers form a Cartesian square on points and on Lie algebras.
The Levi covering has precisely the original finite central kernel. -/
theorem cover : ∃ q, CoverSquare r s p q := by
  obtain ⟨q,h,hd⟩ := a.exists_map b p
  have ker (y : q.hom.ker) : s.hom y.val ∈ p.hom.ker := by
    change p.hom (s.hom y.val) = 1
    rw [h, show q.hom y.val = 1 from y.property, map_one]
  refine ⟨q,c,⟨a.map_surjective b p c q h, a.tangent_surjective b p c q hd, ?_, ?_,
    a.functions b c q h⟩,h,a.lift_kernel b p q h⟩
  · let _ := c.finite
    exact Finite.of_injective (fun y : q.hom.ker ↦ (⟨s.hom y.val, ker y⟩ : p.hom.ker))
      fun _ _ he ↦ Subtype.ext (b.injective (congrArg Subtype.val he))
  intro y k
  apply b.injective
  rw [map_mul, map_mul]
  exact c.central ⟨_,ker y⟩ (s.hom k)

end Stabilizer
end ClassicalFPP.SectionTen
