import ClassicalFPP.NilradicalTopDeterminantEvaluation
import ClassicalFPP.TopTransverseCochainNaturality
import ClassicalFPP.NilradicalMultiplicityFiltration

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open CategoryTheory WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  (hB : AlgebraicPointsSeparate B) (X : GKModule.{u} Q.ambientPair)

local instance : TauCeti.Comodule ℂ B X.V := X.coaction

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "R" => Q.noncompactRadicalDegree
local notation "L" => ⋀[ℂ]^R T
local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation:max "E" n:arg => Q.nilradicalCochainEval hB X n
local notation:max "F" n:arg => Q.nilradicalCochainFiltration hB X n
local notation:max "res" a:arg => mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection a R
local notation:max "ex" a:arg => Q.topTransverseCochainExtension hB X a

/-- A rational map on coefficient values induces a rational map of the
alternating cochains of the full nilradical. -/
def nilradicalCochainValueEnd (p : letI := X.coaction; Hom ℂ B X.V X.V) (n : ℕ) :
    letI := ((J).term n).coaction
    Hom ℂ B ((J).term n).V ((J).term n).V := by
  letI := X.coaction
  letI := ((J).term n).coaction
  let valueEnd := (E n).symm.toLinearMap.comp
    ((p.toLinearMap.compAlternatingMapₗ ℂ).comp (E n).toLinearMap)
  have hE (q : WithConv (B →ₐ[ℂ] ℂ)) (z : ((J).term n).V) :
      E n (atPoint q.ofConv ((J).term n).coaction z) =
        (atPoint q.ofConv X.coaction).compAlternatingMap
          ((E n z).compLinearMap (atPoint (q⁻¹).ofConv Q.radicalCoaction)) := by
    letI : FiniteDimensional ℂ (Q.radicalLeviModule hB).V := inferInstanceAs (FiniteDimensional ℂ Q.u)
    exact cochainPairEval_atPoint hB (Q.radicalLeviModule hB) (Q.leviRestriction X) q n z
  refine ⟨valueEnd, colinear_of_algebraicPoints hB valueEnd (fun q z ↦ ?_)⟩
  apply (E n).injective
  have hF (v : ((J).term n).V) : E n (valueEnd v) = p.toLinearMap.compAlternatingMap (E n v) :=
    (E n).apply_symm_apply _
  rw [hF, hE (toConv q), hE (toConv q), hF]
  apply AlternatingMap.ext
  intro w
  exact (atPoint_natural q p.toLinearMap p.map_coact _).symm

local notation:max "Vop" p:arg n:arg => Q.nilradicalCochainValueEnd hB X p n

@[simp]
theorem nilradicalCochainValueEnd_eval (p : letI := X.coaction; Hom ℂ B X.V X.V)
    (n : ℕ) (z : ((J).term n).V) :
    E n (Vop p n z) = p.toLinearMap.compAlternatingMap (E n z) :=
  (E n).apply_symm_apply _

theorem nilradicalCochainValueEnd_filtration (p : letI := X.coaction; Hom ℂ B X.V X.V)
    {n r : ℕ} {z : ((J).term n).V} (hz : z ∈ F n r) :
    Vop p n z ∈ F n r := by
  change E n (Vop p n z) ∈ transverseCochainFiltration (N).toSubmodule n r
  rw [nilradicalCochainValueEnd_eval]
  intro w hw
  change p (E n z w) = 0
  have hz' : E n z w = 0 := hz w hw
  exact (congrArg (fun v : X.V ↦ p v) hz').trans (map_zero p)

theorem nilradicalCochainValueEnd_topRestrict (p : letI := X.coaction; Hom ℂ B X.V X.V)
    (a : ℕ) (z : ((J).term (a + R)).V) :
    res a (E (a + R) (Vop p (a + R) z)) =
      mixedCochainPostcompose p.toLinearMap a (res a (E (a + R) z)) := by
  refine (congrArg (fun c ↦ res a c)
    (Q.nilradicalCochainValueEnd_eval hB X p (a + R) z)).trans ?_
  apply AlternatingMap.ext
  intro v
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  change res a (p.toLinearMap.compAlternatingMap (E (a + R) z)) v
    (exteriorPower.ιMulti ℂ R w) =
    p (res a (E (a + R) z) v (exteriorPower.ιMulti ℂ R w))
  rw [mixedCochainRestriction_apply, mixedCochainRestriction_apply]
  rfl

/-- A rational operator commuting with the compact nilradical preserves
the cocycles in the highest transverse filtration term. -/
theorem nilradicalCochainValueEnd_topCycle (p : letI := X.coaction; Hom ℂ B X.V X.V)
    (hp : ∀ (x : N) (v : X.V), p (X.action (Q.u.incl x) v) =
      X.action (Q.u.incl x) (p v))
    (z : ((J).term (0 + R)).V) (hz : z ∈ F (0 + R) R) (hcycle : (J).d (0 + R) z = 0) :
    (J).d (0 + R) (Vop p (0 + R) z) = 0 := by
  apply (Q.topNilradicalCycle_iff hB X _ (Q.nilradicalCochainValueEnd_filtration hB X p hz)).mpr
  intro x t
  rw [Q.nilradicalCochainValueEnd_topRestrict]
  change X.action (Q.u.incl x) (p (res 0 (E (0 + R) z) 0 t)) = 0
  rw [← hp, (Q.topNilradicalCycle_iff hB X z hz).mp hcycle x t, map_zero]

/-- Every cochain in the highest transverse filtration term is the
extension of its mixed restriction. -/
theorem extendTransverseCochain_restrict_of_top
    (a : ℕ) (z : ((J).term (a + R)).V) (hz : z ∈ F (a + R) R) :
    ex a (res a (E (a + R) z)) = z := by
  exact congrArg Subtype.val ((Q.topTransverseCochainEquiv hB X a).symm_apply_apply
    (⟨z, hz⟩ : F (a + R) R))

end ClassicalFPP.ProperThetaStableParabolic
