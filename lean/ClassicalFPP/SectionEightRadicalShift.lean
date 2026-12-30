import ClassicalFPP.PairedRowRadical
import ClassicalFPP.SectionEightRestriction
import ClassicalFPP.SectionEightIntervalCartan
import ClassicalFPP.SectionEightLeviCompactSum

/-! The two shifts of the infinitesimal and lowest compact weights
on the retained interval. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n d : ℕ} {t : ℤ}

namespace StarCoordinates
variable (C : StarCoordinates D n) {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)

/-- Vanishing also holds at an isolated zero of the grading, where no
root of the residual semisimple Lie algebra can be used. -/
theorem radical_coordinate_zero (k : Fin n) (hg : C.basis k T.compactGrading = 0) :
    C.basis.repr (Q.rhoU.comp T.includeCompact) k = 0 := by
  let h : Module.Dual ℂ D.h →ₗ[ℂ] ℂ := LinearMap.applyₗ T.compactGrading
  have hα (a : Q.C.h.root) : h (T.root a) = a.1 Q.grading := by
    change Q.C.rootSystem.root a (T.includeCompact T.compactGrading) = _
    rw [T.grading_eq]
    rfl
  have he : Q.rhoU.comp T.includeCompact =
      (1 / 2 : ℂ) • ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < (h (T.root a)).re), T.root a := by
    simp_rw [hα]
    ext H
    simp only [ProperThetaStableParabolic.rhoU,BottomLayerCartan.root,
      LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  rw [he]
  exact orthogonal_radical_coordinate_zero (Fin 0) C.basis T.root
    (C.root_injective T) (C.restricted_range T) h k hg

theorem repr_restrict (ψ : Module.Dual ℂ Q.C.h) :
    C.basis.repr (ψ.comp T.includeCompact) = (C.fullBasis T).repr ψ := by
  let f : Module.Dual ℂ Q.C.h →ₗ[ℂ] Module.Dual ℂ D.h :=
    LinearMap.lcomp ℂ ℂ T.includeCompact
  have he : C.basis.repr.toLinearMap.comp f = (C.fullBasis T).repr.toLinearMap := by
    apply (C.fullBasis T).ext
    intro i
    change C.basis.repr ((C.fullBasis T i).comp T.includeCompact) =
      (C.fullBasis T).repr (C.fullBasis T i)
    rw [C.full_basis_restrict T,Module.Basis.repr_self,Module.Basis.repr_self]
  exact LinearMap.congr_fun he ψ

theorem folded_coordinate_at_zero (k : Fin n) (hg : C.basis k T.compactGrading = 0)
    (ψ : Module.Dual ℂ Q.C.h) :
    (C.foldedBasis T).repr ψ k = (C.fullBasis T).repr ψ k := by
  have hh : height Q (C.fullBasis T k) = 0 := by
    change ((C.fullBasis T k) Q.grading).re = 0
    rw [← T.grading_eq,C.fullBasis_include,← C.basis_apply,hg,Complex.zero_re]
  simp [foldedBasis,nonnegativeHeightBasis,Module.Basis.repr_unitsSMul,hh]

end StarCoordinates

namespace DiagonalChamber

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {C : StarCoordinates D n}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
local notation "S" => Sites.ofWeight m hm hp
variable (T : DiagonalChamber C (Sites.ofWeight m hm hp).shifted) (hD : D.HasKillingNorm)
  (L : Longest (Sites.ofWeight m hm hp) d t) (hd : d < n)
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hP : P.AdjointDefinedOverReal)
local notation "Qᵢ" => T.parabolic hD L hd
local notation "Uᵢ" => T.bottom hD L hd hK hP

theorem grading_zero_iff (j : Fin n) :
    C.basis j (Uᵢ).compactGrading = 0 ↔ j ∈ Set.range L.index := by
  rw [T.compact_grading,C.diagonalElement_apply,Complex.ofReal_eq_zero]
  exact L.contracted_iff j

theorem residual_rhoU (k : Fin d) :
    C.basis.repr ((Qᵢ).rhoU.comp (Uᵢ).includeCompact) (L.index k) = 0 :=
  C.radical_coordinate_zero (Uᵢ) _ ((T.grading_zero_iff hD L hd hK hP _).mpr ⟨k,rfl⟩)

theorem residual_compact_rho (k : Fin d) :
    C.basis.repr (2 • (Uᵢ).leviRhoCompact) (L.index k) = (d : ℂ) - 1 - 2 * k.val := by
  apply C.compact_level_coefficient (Uᵢ) L.index L.index_strictMono k
  intro j
  rw [(T.grading_zero_iff hD L hd hK hP _).mpr ⟨k,rfl⟩]
  exact T.grading_zero_iff hD L hd hK hP j

/-- On the residual block, the shifted fine parameter and the parameter
of the relative induction have the same coordinates, with multiplicities. -/
theorem residual_parameter (ψ : Module.Dual ℂ (Qᵢ).C.h) (k : Fin d) :
    (C.foldedBasis (Uᵢ)).repr ψ (L.index k) =
      (C.fullBasis (Uᵢ)).repr (ψ - (Qᵢ).rhoU) (L.index k) := by
  have hg := (T.grading_zero_iff hD L hd hK hP (L.index k)).mpr ⟨k,rfl⟩
  have h := T.residual_rhoU hD L hd hK hP k
  rw [C.repr_restrict] at h
  rw [C.folded_coordinate_at_zero _ _ hg,map_sub,Finsupp.sub_apply,h,sub_zero]

end DiagonalChamber
end ClassicalFPP.SectionEight
