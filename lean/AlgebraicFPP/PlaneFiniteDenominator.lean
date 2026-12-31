import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneKernelFractions
import ClassicalFPP.ConnectedHopfDomain

/-! A common denominator for a finite-dimensional family of functions. -/
noncomputable section
open CategoryTheory TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 470000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule
variable {A C : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing C] [HopfAlgebra ℂ C]
  [Algebra.FiniteType ℂ A] (w : C →ₐc[ℂ] A)

variable (hw : ∀ p : WithConv (A →ₐ[ℂ] ℂ),
    p.ofConv.comp w.toAlgHom = (1 : WithConv (C →ₐ[ℂ] ℂ)).ofConv → p = 1)
    [IsDomain A]

include hw in
theorem single_denominator (x : A) : ∃ c : C, w c ≠ 0 ∧ x * w c ∈ Set.range w := by
  let L := FractionRing A
  let i := IsScalarTower.toAlgHom ℂ A L
  have hi : Function.Injective i := IsFractionRing.injective A L
  have hs : Algebra.adjoin ℂ (Set.range fun a ↦ i (w a)) ≤ (i.comp w.toAlgHom).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    exact ⟨a,rfl⟩
  obtain ⟨u,hu,v,hv,he⟩ := IntermediateField.mem_adjoin_iff_div.mp (quotient_fraction w hw i x)
  by_cases hz : v = 0
  · have hx : x = 0 := hi (by rw [he,hz,div_zero,map_zero])
    exact ⟨1,by rw [map_one];exact one_ne_zero,0,by rw [hx,zero_mul,map_zero]⟩
  obtain ⟨d,rfl⟩ := hs hu
  obtain ⟨c,rfl⟩ := hs hv
  change i (w c) ≠ 0 at hz
  exact ⟨c,fun h ↦ hz (by rw [h,map_zero]),d,hi (by rw [map_mul];exact ((eq_div_iff hz).mp he).symm)⟩

include hw in
theorem finite_denominator {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] A) : ∃ c : C, w c ≠ 0 ∧ ∀ v : V, f v * w c ∈ Set.range w := by
  let b := Module.finBasis ℂ V
  choose c hc hm using fun i ↦ single_denominator w hw (f (b i))
  let s : Finset (Fin (Module.finrank ℂ V)) := Finset.univ
  refine ⟨∏ i ∈ s, c i,by rw [map_prod];exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hc i),?_⟩
  have H (i) : f (b i) * w (∏ j ∈ s, c j) ∈ Set.range w := by
    obtain ⟨y,hy⟩ := hm i
    refine ⟨y * ∏ j ∈ s.erase i, c j,?_⟩
    rw [map_mul,hy,mul_assoc,←map_mul,Finset.mul_prod_erase s c (Finset.mem_univ i)]
  intro v
  change f v * w _ ∈ w.toAlgHom.range
  rw [← b.sum_repr v]
  rw [map_sum,Finset.sum_mul]
  exact Subalgebra.sum_mem _ fun i _ ↦ by
    rw [map_smul,smul_mul_assoc]
    exact Subalgebra.smul_mem _ (H i) _

#print axioms finite_denominator
end ClassicalFPP.ABPTV.InvariantDifferentials
