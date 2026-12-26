import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.CompactLieReductive
import ClassicalFPP.CompactLeviLieCartan

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

universe u

private theorem centralRadical_of_lieEquiv
    {U V : Type u} [LieRing U] [LieAlgebra ℂ U] [LieRing V] [LieAlgebra ℂ V]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [HasCentralRadical ℂ V]
    (e : U ≃ₗ⁅ℂ⁆ V) : HasCentralRadical ℂ U := by
  let I := radical ℂ U
  let J := I.map e.toLieHom
  let f : I →ₗ⁅ℂ⁆ J :=
    { toFun := fun x ↦ ⟨e x, LieIdeal.mem_map (f := e.toLieHom) x.property⟩
      map_add' := fun x y ↦ Subtype.ext (e.map_add x y)
      map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x)
      map_lie' := fun {x y} ↦ Subtype.ext (e.map_lie x y) }
  have hf : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective e.surjective y.property
    exact ⟨x, Subtype.ext hx⟩
  letI : IsSolvable J := hf.lieAlgebra_isSolvable
  have hJ : J ≤ radical ℂ V := (LieIdeal.solvable_iff_le_radical ℂ V J).mp inferInstance
  apply hasCentralRadical_of_radical_le
  intro x hx
  have he : e x ∈ radical ℂ V := hJ (LieIdeal.mem_map (f := e.toLieHom) hx)
  rw [radical_eq_center] at he
  apply (mem_maxTrivSubmodule ℂ U U x).mpr
  intro y
  apply e.injective
  change e ⁅y, x⁆ = e (0 : U)
  rw [e.map_lie, map_zero]
  exact (mem_maxTrivSubmodule ℂ V V (e x)).mp he (e y)

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => Q.l.comap P.k.incl

/-- The real centralizer of a compact grading direction inside the fixed
algebra of the Cartan involution. -/
private def realCompactCentralizer (P : CartanPair A₀ g₀) (T : P.kReal) :
    LieSubalgebra ℝ g₀ where
  carrier := {x | x ∈ P.kReal ∧ ⁅x, (T : g₀)⁆ = 0}
  zero_mem' := ⟨P.kReal.zero_mem, zero_lie _⟩
  add_mem' := fun hx hy ↦ ⟨P.kReal.add_mem hx.1 hy.1,
    by rw [add_lie, hx.2, hy.2, add_zero]⟩
  smul_mem' := fun c _ hx ↦ ⟨P.kReal.smul_mem c hx.1,
    by rw [smul_lie, hx.2, smul_zero]⟩
  lie_mem' := fun {x y} hx hy ↦ ⟨P.kReal.lie_mem hx.1 hy.1, by
    have hy' : ⁅(T : g₀), y⁆ = 0 := by rw [← lie_skew, hy.2, neg_zero]
    have hx' : ⁅(T : g₀), x⁆ = 0 := by rw [← lie_skew, hx.2, neg_zero]
    rw [← lie_skew, leibniz_lie, hy', hx', lie_zero, zero_lie, add_zero, neg_zero]⟩

/-- The complexification of the real compact centralizer is the actual
intersection of the compact and Levi Lie subalgebras. -/
private theorem complexified_realCompactCentralizer (T : P.kReal)
    (hT : (Q.grading : 𝔤) = Complex.I ⊗ₜ[ℝ] (T : g₀)) :
    complexifiedLieSubalgebra (realCompactCentralizer P T) = P.k ⊓ Q.l := by
  ext z
  have hbracket :
      ⁅(Q.grading : 𝔤), z⁆ = -Complex.I • ⁅z, (1 : ℂ) ⊗ₜ[ℝ] (T : g₀)⁆ := by
    have hz : Complex.I ⊗ₜ[ℝ] (T : g₀) =
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (T : g₀)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    let v : 𝔤 := (1 : ℂ) ⊗ₜ[ℝ] (T : g₀)
    have h : ⁅Complex.I • v, z⁆ = Complex.I • ⁅v, z⁆ := smul_lie Complex.I v z
    rw [hT, hz]
    exact h.trans (by rw [← lie_skew v z, smul_neg, neg_smul])
  have hzero :
      ⁅z, (1 : ℂ) ⊗ₜ[ℝ] (T : g₀)⁆ = 0 ↔
        ⁅complexificationPart Complex.reLm z, (T : g₀)⁆ = 0 ∧
        ⁅complexificationPart Complex.imLm z, (T : g₀)⁆ = 0 := by
    let w := ⁅z, (1 : ℂ) ⊗ₜ[ℝ] (T : g₀)⁆
    constructor
    · intro hw
      exact ⟨by simpa only [w, complexificationPart_lie_one_tmul, map_zero] using
        congrArg (complexificationPart Complex.reLm) hw,
        by simpa only [w, complexificationPart_lie_one_tmul, map_zero] using
        congrArg (complexificationPart Complex.imLm) hw⟩
    · rintro ⟨hr, hi⟩
      change w = 0
      rw [complexification_eq_parts w]
      simp only [w, complexificationPart_lie_one_tmul, hr, hi, TensorProduct.tmul_zero, add_zero]
  change _ ↔ z ∈ complexifiedLieSubalgebra P.kReal ∧ z ∈ Q.l
  rw [mem_complexifiedLieSubalgebra_iff, mem_complexifiedLieSubalgebra_iff,
    Q.mem_levi_iff_grading_lie_eq_zero, hbracket, smul_eq_zero,
    or_iff_right (neg_ne_zero.mpr Complex.I_ne_zero), hzero]
  change (_ ∧ _) ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  tauto

/-- The actual compact Levi Lie algebra has central solvable radical. -/
theorem ProperThetaStableParabolic.compactLevi_hasCentralRadical :
    HasCentralRadical ℂ L := by
  obtain ⟨T, hT⟩ := Q.imaginary_compact
  let H := realCompactCentralizer P T
  letI : HasCentralRadical ℂ (ℂ ⊗[ℝ] H) :=
    hasCentralRadical_complexification_of_fixed_image P.theta P.isCartan
      H.incl Subtype.val_injective
      (fun x ↦ (mem_fixedLieSubalgebra P.theta _).mp x.property.1)
  let f := complexificationLieHom H.incl
  have hf : Function.Injective f :=
    injective_complexification_of_injective H.incl.toLinearMap Subtype.val_injective
  let e : (ℂ ⊗[ℝ] H) ≃ₗ⁅ℂ⁆ (P.k ⊓ Q.l : LieSubalgebra ℂ 𝔤) :=
    (LieEquiv.ofInjective f hf).trans
      (LieEquiv.ofEq _ _ (congrArg SetLike.coe (complexified_realCompactCentralizer Q T hT)))
  let j : L →ₗ⁅ℂ⁆ (P.k ⊓ Q.l : LieSubalgebra ℂ 𝔤) :=
    { toFun := fun x ↦ ⟨(x.val : 𝔤), x.val.property, x.property⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl
      map_lie' := fun {_ _} ↦ Subtype.ext rfl }
  have hj : Function.Bijective j :=
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : ↥(P.k ⊓ Q.l : LieSubalgebra ℂ 𝔤) ↦ z.val) h)),
      fun y ↦ ⟨⟨⟨y.val, y.property.1⟩, y.property.2⟩, rfl⟩⟩
  exact centralRadical_of_lieEquiv ((LieEquiv.ofBijective j hj).trans e.symm)

/-- The algebraic tangent Lie algebra of the original compact group has
central solvable radical. -/
theorem CartanPair.ambientTangent_hasCentralRadical (P : CartanPair A₀ g₀) :
    HasCentralRadical ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) := by
  let e := P.compactTangentEquiv.symm
  letI := P.compact_hasCentralRadical
  letI := FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  exact centralRadical_of_lieEquiv e

variable {Q} {D : CompactWeightData P} (C : BottomLayerCartan D Q)

include C in
/-- The algebraic tangent Lie algebra of the compact Levi group has
central solvable radical. -/
theorem BottomLayerCartan.leviTangent_hasCentralRadical :
    HasCentralRadical ℂ (AlgebraicGroupLieAlgebra ℂ B) := by
  let e := C.compactLeviLieEquiv
  letI := Q.compactLevi_hasCentralRadical
  letI := FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  exact centralRadical_of_lieEquiv e

end ClassicalFPP
