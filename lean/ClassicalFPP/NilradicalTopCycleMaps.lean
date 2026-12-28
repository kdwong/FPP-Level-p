import ClassicalFPP.NilradicalCohomologyExactSequence
import ClassicalFPP.PairCohomologyMaps
import ClassicalFPP.TopNilradicalInvariantMultiplicity

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open CategoryTheory TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B)

local notation "R" => Q.noncompactRadicalDegree
local notation "Res" => restrictCompactFunctor Q.compactPairRestriction
local notation:max "J" M:arg => Q.nilradicalComplexAtLevi hB ((Res).obj M)
local notation "F" => Q.nilradicalComplexAtLeviFunctor hB
local notation:max "cmp" f:arg => (F).map ((Res).map f)
local notation:max "E" M:arg => Q.nilradicalCochainEval hB ((Res).obj M)

variable {M N : Representations.{u} P.pairCoordinates}

private theorem nilradicalCochainMap_comm (f : M ⟶ N) (n : ℕ) (z : ((J M).term n).V) :
    (J N).d n (linearMap ((cmp f).f n) z) =
      linearMap ((cmp f).f (n + 1)) ((J M).d n z) := by
  have he : (cmp f).f n ≫ (J N).toCategorical.d n (n + 1) =
      (J M).toCategorical.d n (n + 1) ≫ (cmp f).f (n + 1) :=
    (cmp f).comm n (n + 1)
  rw [Cochain.toCategorical_d, Cochain.toCategorical_d] at he
  exact LinearMap.congr_fun (congrArg linearMap he) z

/-- The coefficient morphism on the native nilradical cocycle quotient. -/
def mapNilradicalCohomology (f : M ⟶ N) (n : ℕ) :
    Q.nilradicalCohomology hB M n ⟶ Q.nilradicalCohomology hB N n :=
  Cochain.mapCohomology ((cmp f).f) (Q.nilradicalCochainMap_comm hB f) n

private theorem nilradicalCochainMap_eval (f : M ⟶ N) (n : ℕ) (z : ((J M).term n).V) :
    E N n (linearMap ((cmp f).f n) z) =
      (linearMap f).compAlternatingMap (E M n z) :=
  Q.nilradicalTerm_map_eval hB ((Res).map f) n z

private theorem nilradicalCochainMap_filtration (f : M ⟶ N) (n p : ℕ)
    {z : ((J M).term n).V} (hz : z ∈ Q.nilradicalCochainFiltration hB ((Res).obj M) n p) :
    linearMap ((cmp f).f n) z ∈ Q.nilradicalCochainFiltration hB ((Res).obj N) n p := by
  intro v hv
  change E N n (linearMap ((cmp f).f n) z) v = 0
  rw [Q.nilradicalCochainMap_eval hB f]
  exact (congrArg (linearMap f) (hz v hv)).trans (map_zero _)

private theorem nilradicalCochainMap_injective (f : M ⟶ N)
    (hf : Function.Injective (linearMap f)) (n : ℕ) :
    Function.Injective (linearMap ((cmp f).f n)) := by
  intro x y hxy
  apply (E M n).injective
  apply AlternatingMap.ext
  intro v
  apply hf
  have he := congrArg (fun z ↦ E N n z v) hxy
  have hv (u : ((J M).term n).V) :=
    DFunLike.congr_fun (Q.nilradicalCochainMap_eval hB f n u) v
  exact (hv x).symm.trans (he.trans (hv y))

private theorem nilradicalCochainMap_cycle (f : M ⟶ N) (n : ℕ)
    (z : ((J M).term n).V) (hz : (J M).d n z = 0) :
    (J N).d n (linearMap ((cmp f).f n) z) = 0 :=
  (Q.nilradicalCochainMap_comm hB f n z).trans
    ((congrArg (linearMap ((cmp f).f (n + 1))) hz).trans (map_zero _))

section Multiplicity
variable {T : Type v} [AddCommGroup T] [Module ℂ T] [TauCeti.Comodule ℂ B T]
local notation:max "Z" M:arg => Q.topNilradicalMultiplicityCycles hB ((Res).obj M) (T := T)
local notation:max "cl" M:arg => Q.nilradicalMultiplicityCycleClass hB ((Res).obj M) (U := T)

/-- The map on filtered top-transverse cocycles of the prescribed compact
Levi type. -/
def mapTopNilradicalMultiplicityCycles (f : M ⟶ N) : Z M →ₗ[ℂ] Z N := by
  let _ := ((J M).term (0 + R)).coaction
  let _ := ((J N).term (0 + R)).coaction
  let _ := ((J N).term (0 + R + 1)).coaction
  let g : (J M).term (0 + R) ⟶ (J N).term (0 + R) := (cmp f).f (0 + R)
  let p := toComoduleHom (morphism_intertwines g)
  exact
    { toFun := fun z ↦ ⟨p.comp z.val,
        ⟨fun t ↦ Q.nilradicalCochainMap_filtration hB f (0 + R) R (z.property.1 t),
          Hom.ext fun t ↦ Q.nilradicalCochainMap_cycle hB f (0 + R) (z.val t)
            (DFunLike.congr_fun z.property.2 t)⟩⟩
      map_add' := fun z w ↦ Subtype.ext (Hom.comp_add p z.val w.val)
      map_smul' := fun t z ↦ Subtype.ext (Hom.comp_smul t p z.val) }

@[simp] theorem mapTopNilradicalMultiplicityCycles_apply (f : M ⟶ N) (z : Z M) (t : T) :
    (Q.mapTopNilradicalMultiplicityCycles hB f z).val t =
      linearMap ((cmp f).f (0 + R)) (z.val t) := rfl

theorem mapTopNilradicalMultiplicityCycles_injective (f : M ⟶ N)
    (hf : Function.Injective (linearMap f)) :
    Function.Injective (Q.mapTopNilradicalMultiplicityCycles hB f (T := T)) := by
  intro z w hz
  let _ := ((J M).term (0 + R)).coaction
  apply Subtype.ext
  apply Hom.ext
  intro t
  apply Q.nilradicalCochainMap_injective hB f hf (0 + R)
  exact congrArg (fun a : Z N ↦ a.val t) hz

/-- Passing to cohomology commutes with transport of the top cocycle. -/
theorem mapTopNilradicalMultiplicityCycles_class (f : M ⟶ N) (z : Z M) (t : T) :
    (cl N (0 + R)
      ⟨(Q.mapTopNilradicalMultiplicityCycles hB f z).val,
        (Q.mapTopNilradicalMultiplicityCycles hB f z).property.2⟩) t =
      linearMap (Q.mapNilradicalCohomology hB f (0 + R))
        ((cl M (0 + R) ⟨z.val, z.property.2⟩) t) := rfl


/-- Determinant evaluation of a top cocycle commutes with the coefficient
morphism. -/
theorem mapTopNilradicalMultiplicityCycles_evaluation (f : M ⟶ N) (z : Z M) (t : T)
    (ω : ⋀[ℂ]^R (Q.u ⧸ (P.k.comap Q.u.incl).toSubmodule)) :
    mixedCochainRestriction (P.k.comap Q.u.incl).incl.toLinearMap Q.transverseRadicalSection 0 R
      (E N (0 + R) ((Q.mapTopNilradicalMultiplicityCycles hB f z).val t)) 0 ω =
      linearMap f (mixedCochainRestriction (P.k.comap Q.u.incl).incl.toLinearMap
        Q.transverseRadicalSection 0 R (E M (0 + R) (z.val t)) 0 ω) := by
  have he := Q.nilradicalCochainMap_eval hB f (0 + R) (z.val t)
  refine (congrArg (fun w ↦ mixedCochainRestriction (P.k.comap Q.u.incl).incl.toLinearMap
    Q.transverseRadicalSection 0 R w 0 ω) he).trans ?_
  exact LinearMap.congr_fun (exteriorPower.alternatingMapLinearEquiv_comp
    (linearMap f) (E M (0 + R) (z.val t)))
    (wedgeProduct (exteriorPower.map 0 (P.k.comap Q.u.incl).incl.toLinearMap
      (exteriorPower.ιMulti ℂ 0 0)) (exteriorPower.map R Q.transverseRadicalSection ω))

end Multiplicity
end ClassicalFPP.ProperThetaStableParabolic
