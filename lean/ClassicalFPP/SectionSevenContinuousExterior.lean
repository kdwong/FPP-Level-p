import ClassicalFPP.SectionSevenRealExterior
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! Continuity of the real Clifford lift for the ordinary
finite-dimensional module topologies. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
  ClassicalFPP.SectionSix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

open Matrix

variable (n : ℕ)
local notation "E" => ExteriorAlgebra ℂ (Fin n → ℂ)
local notation "V" => CliffordAlgebra (splitForm n)
local notation "F" => spinPolarizationCliffordEquiv n

private theorem positiveMatrix_continuous :
    Continuous (fun A : GLPos (Fin n) ℝ ↦ (positiveMatrix n A).val) := by
  have h : Continuous (fun A : GLPos (Fin n) ℝ ↦ A.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  exact continuous_matrix (fun i j ↦ Complex.continuous_ofReal.comp (h.matrix_elem i j))

private theorem determinantRoot_continuous :
    Continuous (fun A : GLPos (Fin n) ℝ ↦ (determinantRoot n A : ℂ)⁻¹) := by
  apply Continuous.inv₀ _ (fun A ↦ Units.ne_zero (determinantRoot n A))
  have h : Continuous (fun A : GLPos (Fin n) ℝ ↦ A.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h.matrix_det)

section
variable [TopologicalSpace (ExteriorAlgebra ℂ (Fin n → ℂ))]
    [IsModuleTopology ℝ (ExteriorAlgebra ℂ (Fin n → ℂ))]

private theorem exterior_map_continuous (x : E) :
    Continuous (fun A : GLPos (Fin n) ℝ ↦
      ExteriorAlgebra.map (Matrix.toLin' (positiveMatrix n A).val) x) := by
  let _ : FiniteDimensional ℂ (E) := Module.Finite.of_basis (Pi.basisFun ℂ (Fin n)).ExteriorAlgebra
  let _ : FiniteDimensional ℝ (E) := Module.Finite.trans ℂ (E)
  let _ := IsModuleTopology.isTopologicalRing ℝ (E)
  let _ : IsModuleTopology ℝ (Fin n → ℂ) := isModuleTopologyOfFiniteDimensional
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [AlgHom.commutes]
    exact continuous_const
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | ι_mul x v hx =>
    simp only [map_mul, ExteriorAlgebra.map_apply_ι, Matrix.toLin'_apply]
    exact ((IsModuleTopology.continuous_of_linearMap ((ExteriorAlgebra.ι ℂ
      (M := Fin n → ℂ)).restrictScalars ℝ)).comp
        ((positiveMatrix_continuous n).matrix_mulVec (continuous_const (y := v)))).mul hx

theorem exteriorLift_continuous (x : E) :
    Continuous (fun A : GLPos (Fin n) ℝ ↦ (F) (exteriorLift n A) x) := by
  let _ : FiniteDimensional ℂ (E) := Module.Finite.of_basis (Pi.basisFun ℂ (Fin n)).ExteriorAlgebra
  let _ : FiniteDimensional ℝ (E) := Module.Finite.trans ℂ (E)
  let _ := IsModuleTopology.isTopologicalRing ℝ (E)
  let _ : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional
  have hc := IsModuleTopology.continuous_of_linearMap
    ((Algebra.linearMap ℂ (E)).restrictScalars ℝ)
  have h := (hc.comp (determinantRoot_continuous n)).mul (exterior_map_continuous n x)
  apply h.congr
  intro A
  rw [spinPolarizationCliffordEquiv_apply]
  change algebraMap ℂ (E) _ * _ =
    spinPolarizationCliffordAction n
      (polarizedCliffordLift n (positiveMatrix n A) (determinantRoot n A)) x
  rw [polarizedCliffordLift_action, Algebra.smul_def]

end

theorem realExterior_continuous [TopologicalSpace (V)] [IsModuleTopology ℝ (V)] :
    Continuous (realExterior n) := by
  let _ := IsModuleTopology.toContinuousAdd ℝ (V)
  let b := (Pi.basisFun ℂ (Fin n)).ExteriorAlgebra
  let _ : FiniteDimensional ℂ (E) := Module.Finite.of_basis b
  let _ : FiniteDimensional ℝ (E) := Module.Finite.trans ℂ (E)
  let _ : TopologicalSpace (E) := moduleTopology ℝ (E)
  let _ := IsModuleTopology.isTopologicalRing ℝ (E)
  let j : (V) →ₗ[ℝ] (Finset (Fin n) → (E)) :=
    { toFun a i := (F) (splitEmbedding n a) (b i)
      map_add' a t := by ext; simp
      map_smul' r a := by
        funext i
        exact congrArg (fun f : End ℂ (E) ↦ f (b i))
          (map_smul (((F).restrictScalars ℝ).toAlgHom.comp (splitEmbedding n)) r a) }
  have hj : Function.Injective j := by
    intro a t h
    apply splitEmbedding_injective n
    apply (F).injective
    exact b.ext (fun i ↦ congrFun h i)
  obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have hc : Continuous (fun A : GLPos (Fin n) ℝ ↦ j (realExterior n A)) := by
    apply continuous_pi
    intro i
    change Continuous (fun A ↦ (F) (splitEmbedding n (realExterior n A)) (b i))
    simp only [realExterior_embedding]
    exact exteriorLift_continuous n _
  exact ((IsModuleTopology.continuous_of_linearMap p).comp hc).congr
    (fun A ↦ LinearMap.congr_fun hp (realExterior n A))

end ClassicalFPP.SectionSeven
