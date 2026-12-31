import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenAlgebraicOrientation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra

/-! The algebra of the subgroup of positive product determinant.
The sign involution has exactly the expected even algebra. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K g V : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {χ : K →* ℤˣ} {r : K} {π : g →ₗ⁅ℂ⁆ End ℂ V}

namespace Reflection
local notation "J" => jointActionAlgebra (ρ.comp χ.ker.subtype) π

variable (R : Reflection χ r)
    (cov : ∀ X, ∃ Y, ∀ v, π X (ρ r v) = ρ r (π Y v))

include R cov
theorem stable_algebra {f : End ℂ V} (hf : f ∈ J) : ρ r * f * ρ r ∈ J := by
  have hr : ρ r * ρ r = 1 := by rw [← map_mul, R.square, map_one]
  refine Algebra.adjoin_induction (p := fun a _ ↦ ρ r * a * ρ r ∈ J) ?_ ?_ ?_ ?_ hf
  · rintro _ (⟨k,rfl⟩|⟨X,rfl⟩)
    · change ρ r * ρ k.val * ρ r ∈ J
      rw [← map_mul, ← map_mul]
      exact (jointActionCompactHom (ρ.comp χ.ker.subtype) π ⟨_,R.conj k.property⟩).property
    obtain ⟨Y,hy⟩ := cov X
    have he : ρ r * π X * ρ r = π Y := by
      ext v
      simp only [End.mul_apply,hy,R.twice]
    rw [he]
    exact (jointActionLieHom (ρ.comp χ.ker.subtype) π Y).property
  · intro a
    rw [(Algebra.commutes a (ρ r)).symm, mul_assoc, hr,mul_one]
    exact (J).algebraMap_mem a
  · intro a b _ _ ha hb
    rw [mul_add,add_mul]
    exact (J).add_mem ha hb
  intro a b _ _ ha hb
  have e : ρ r * (a*b) * ρ r = (ρ r * a * ρ r) * (ρ r * b * ρ r) := by
    rw [← mul_assoc _ (ρ r * b), ← mul_assoc _ (ρ r) b, mul_assoc _ (ρ r) (ρ r), hr, mul_one, mul_assoc (ρ r) a]
  rw [e]
  exact (J).mul_mem ha hb

/-- Every operator in the full joint algebra is the sum of an
operator of positive parity and such an operator times a reflection. -/
theorem even_odd {a : End ℂ V} (ha : a ∈ jointActionAlgebra ρ π) :
    ∃ b ∈ J, ∃ c ∈ J, a = b + c * ρ r := by
  have hr : ρ r * ρ r = 1 := by rw [← map_mul, R.square, map_one]
  have even (b : End ℂ V) (hb : b ∈ J) : ∃ y ∈ J, ∃ z ∈ J, b = y + z * ρ r :=
    ⟨b,hb,0,(J).zero_mem, by rw [zero_mul,add_zero]⟩
  refine Algebra.adjoin_induction (p := fun f _ ↦ ∃ b ∈ J, ∃ c ∈ J, f = b + c * ρ r)
    ?_ (fun z ↦ even _ ((J).algebraMap_mem z)) ?_ ?_ ha
  · rintro _ (⟨k,rfl⟩|⟨X,rfl⟩)
    · rcases Int.units_eq_one_or (χ k) with e|e
      · exact even _ (jointActionCompactHom (ρ.comp χ.ker.subtype) π ⟨k,e⟩).property
      have ek : χ (k*r) = 1 := by rw [map_mul,e,R.sign,Int.units_mul_self]
      exact ⟨0,(J).zero_mem,ρ (k*r),
        (jointActionCompactHom (ρ.comp χ.ker.subtype) π ⟨k*r,ek⟩).property,
        by rw [zero_add,map_mul,mul_assoc,hr,mul_one]⟩
    exact even _ (jointActionLieHom (ρ.comp χ.ker.subtype) π X).property
  · rintro _ _ _ _ ⟨b,hb,c,hc,rfl⟩ ⟨d,hd,e,he,rfl⟩
    exact ⟨_,(J).add_mem hb hd,_,(J).add_mem hc he,by rw [add_mul]; abel⟩
  rintro _ _ _ _ ⟨b,hb,c,hc,rfl⟩ ⟨d,hd,e,he,rfl⟩
  refine ⟨_,(J).add_mem ((J).mul_mem hb hd) ((J).mul_mem hc (R.stable_algebra cov he)),
    _,(J).add_mem ((J).mul_mem hb he) ((J).mul_mem hc (R.stable_algebra cov hd)),?_⟩
  simp only [add_mul,mul_add,mul_assoc,hr,mul_one]
  abel

end Reflection

theorem Orientation.commutes_joint (T : Orientation χ ρ)
    (h : ∀ X v, T.op (π X v) = π X (T.op v))
    {a : End ℂ V} (ha : a ∈ jointActionAlgebra (ρ.comp χ.ker.subtype) π) :
    ∀ v, T.op (a v) = a (T.op v) := by
  have hc : Commute T.op a := by
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha
    rintro _ (⟨k,rfl⟩|⟨X,rfl⟩)
    · change T.op * ρ k.val = ρ k.val * T.op
      ext v
      rw [End.mul_apply,End.mul_apply,T.twist,show χ k.val = 1 from k.property,
        signValue_one,one_smul]
    exact LinearMap.ext (h X)
  exact LinearMap.congr_fun hc.eq

end ClassicalFPP.SectionSeven
