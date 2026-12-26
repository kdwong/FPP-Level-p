import ClassicalFPP.NestedBlockModular
import ClassicalFPP.TypeABlockDeterminant

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Matrix Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] locallyCompactSpace_typeAParabolic locallyCompactSpace_nestedBlockParabolic

/-- Combining the two inner determinant coordinates into the outer second coordinate. -/
def mergeBlockCoordinates : (ℝ × (ℝ × ℝ)) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((LinearMap.fst ℝ ℝ ℝ) + (LinearMap.snd ℝ ℝ ℝ)).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The full fine parameter associated with arbitrary outer and inner split parameters. -/
def stagedBlockParameter (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) : (ℝ × (ℝ × ℝ)) →ₗ[ℝ] ℂ :=
  ν.comp mergeBlockCoordinates + μ.comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem stagedBlockParameter_surjective : Function.Surjective
    (fun p : ((ℝ × ℝ) →ₗ[ℝ] ℂ) × ((ℝ × ℝ) →ₗ[ℝ] ℂ) ↦ stagedBlockParameter p.1 p.2) := by
  intro ζ
  let ν := ζ.comp ((LinearMap.inl ℝ ℝ (ℝ × ℝ)).comp (LinearMap.fst ℝ ℝ ℝ))
  let μ := ζ.comp (LinearMap.inr ℝ ℝ (ℝ × ℝ))
  refine ⟨(ν,μ), ?_⟩
  apply LinearMap.ext
  intro t
  rcases t with ⟨a,b,c⟩
  change ζ (a,(0,0)) + ζ (0,(b,c)) = ζ (a,(b,c))
  rw [← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))

/-- Logarithmic absolute determinants of the three original diagonal blocks. -/
def nestedBlockLog (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    N[e,f] →* Multiplicative (ℝ × (ℝ × ℝ)) where
  toFun g := Multiplicative.ofAdd
    ((logAbsDet (nestedBlockProjection e f g).1).toAdd,
      (blockLog f (nestedBlockProjection e f g).2).toAdd)
  map_one' := by apply Multiplicative.toAdd.injective; simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change ((logAbsDet (nestedBlockProjection e f (g * h)).1).toAdd,
      (blockLog f (nestedBlockProjection e f (g * h)).2).toAdd) = _
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul]
    rfl

theorem continuous_nestedBlockLog (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    Continuous (fun g ↦ (nestedBlockLog e f g).toAdd) := by
  letI := typeAParabolicChartedSpace (typeATwoBlockWeights f)
  exact (contMDiff_logAbsDet.continuous.comp (continuous_nestedBlockProjection e f).fst).prodMk
    ((contMDiff_blockLog f).continuous.comp (continuous_nestedBlockProjection e f).snd)

/-- The outer determinant coordinate includes both inner blocks, including their central twists. -/
theorem nestedBlockLog_coarse (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (g : N[e,f]) :
    (blockLog e g.val).toAdd = mergeBlockCoordinates (nestedBlockLog e f g).toAdd := by
  apply Prod.ext
  · rfl
  · exact logAbsDet_eq_sum_blockLog f (nestedBlockProjection e f g).2

theorem parameterCharacter_nestedBlock (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) (g : N[e,f]) :
    parameterCharacter (nestedBlockLog e f) (stagedBlockParameter ν μ) g =
      parameterCharacter (blockLog e) ν g.val *
        parameterCharacter (blockLog f) μ (nestedBlockProjection e f g).2 := by
  apply Units.ext
  simp only [Units.val_mul, parameterCharacter_apply]
  change Complex.exp (ν (mergeBlockCoordinates (nestedBlockLog e f g).toAdd) +
      μ ((nestedBlockLog e f g).toAdd).2) =
    Complex.exp (ν (blockLog e g.val).toAdd) *
      Complex.exp (μ (blockLog f (nestedBlockProjection e f g).2).toAdd)
  rw [← nestedBlockLog_coarse, Complex.exp_add]
  rfl

/-- The half-sum of roots in the three determinant coordinates. -/
def nestedHalfRootFunctional (_e : J ≃ A ⊕ D) (_f : D ≃ B ⊕ C) :
    (ℝ × (ℝ × ℝ)) →ₗ[ℝ] ℂ :=
  stagedBlockParameter (halfRootFunctional (A := A) (D := D))
    (halfRootFunctional (A := B) (D := C))

theorem nestedHalfRootFunctional_apply (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (x y z : ℝ) :
    nestedHalfRootFunctional e f (x,(y,z)) =
      (((((Fintype.card B : ℝ) + Fintype.card C) * x +
        ((Fintype.card C : ℝ) - Fintype.card A) * y -
        ((Fintype.card A : ℝ) + Fintype.card B) * z) / 2 : ℝ) : ℂ) := by
  have hd : (Fintype.card D : ℝ) = Fintype.card B + Fintype.card C := by
    exact_mod_cast (Fintype.card_congr f).trans Fintype.card_sum
  change halfRootFunctional (A := A) (D := D) (x,y + z) +
    halfRootFunctional (A := B) (D := C) (y,z) = _
  rw [halfRootFunctional_apply, halfRootFunctional_apply, hd]
  push_cast
  ring

theorem halfModularCharacter_eq_nestedParameterCharacter (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (halfModularCharacter : N[e,f] →* ℂˣ) =
      parameterCharacter (nestedBlockLog e f) (nestedHalfRootFunctional e f) := by
  apply MonoidHom.ext
  intro g
  rw [halfModularCharacter_nestedBlockParabolic,
    halfModularCharacter_eq_parameterCharacter e,
    halfModularCharacter_eq_parameterCharacter f]
  exact (parameterCharacter_nestedBlock e f
    (halfRootFunctional (A := A) (D := D))
    (halfRootFunctional (A := B) (D := C)) g).symm

theorem normalizedCharacter_eq_nestedParameterCharacter (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ζ : (ℝ × (ℝ × ℝ)) →ₗ[ℝ] ℂ) :
    normalizedParameterCharacter halfModularCharacter (nestedBlockLog e f) ζ =
      parameterCharacter (nestedBlockLog e f) (ζ + nestedHalfRootFunctional e f) := by
  rw [halfModularCharacter_eq_nestedParameterCharacter e f]
  apply MonoidHom.ext
  intro g
  apply Units.ext
  simp only [normalizedParameterCharacter, MonoidHom.mul_apply, Units.val_mul,
    parameterCharacter_apply, LinearMap.add_apply, Complex.exp_add]
  exact mul_comm _ _

/-- The actual normalized characters factor for all outer and inner split parameters. -/
theorem normalizedCharacter_nestedBlock (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) (g : N[e,f]) :
    normalizedParameterCharacter halfModularCharacter (nestedBlockLog e f)
      (stagedBlockParameter ν μ) g =
      normalizedParameterCharacter halfModularCharacter (blockLog e) ν g.val *
        normalizedParameterCharacter halfModularCharacter (blockLog f) μ
          (nestedBlockProjection e f g).2 := by
  change halfModularCharacter g * parameterCharacter (nestedBlockLog e f)
      (stagedBlockParameter ν μ) g =
    (halfModularCharacter g.val * parameterCharacter (blockLog e) ν g.val) *
      (halfModularCharacter (nestedBlockProjection e f g).2 *
        parameterCharacter (blockLog f) μ (nestedBlockProjection e f g).2)
  rw [halfModularCharacter_nestedBlockParabolic, parameterCharacter_nestedBlock]
  ac_rfl

end ClassicalFPP.MatrixNormalization
