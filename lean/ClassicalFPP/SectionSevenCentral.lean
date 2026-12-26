import ClassicalFPP.SectionSevenRank
import ClassicalFPP.SectionSevenMinimal
import ClassicalFPP.SectionThreeCentralFactor

/-! The common central twist of the moving lines or planes. We use
absolute determinants for each general linear block. -/

noncomputable section
open Representation Module MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {r : ℕ}

def exponent (x : Fin r → ℝ) : Dual ℂ (Fin r → ℂ) := ∑ i, (x i : ℂ) • LinearMap.proj i

def central (I : Finset (Fin r)) : Dual ℂ (Fin r → ℂ) := ∑ i ∈ I, LinearMap.proj i

theorem exponent_move (x : Fin r → ℝ) (I : Finset (Fin r)) (v : ℝ) :
    exponent (move I x v) = exponent x + (v : ℂ) • central I := by
  unfold exponent central
  rw [Finset.smul_sum]
  conv_rhs => rhs; arg 1; rw [show I = Finset.univ.filter (· ∈ I) by ext; simp]
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ by by_cases hi : i ∈ I <;> simp [move, hi, add_smul])

def logDet (a : Fin r → ℝ) : Fin r → ℂ := fun i ↦ Real.log |a i|

theorem central_derived {a : Fin r → ℝ} {I : Finset (Fin r)}
    (h : ∏ i ∈ I, |a i| = 1) : central I (logDet a) = 0 := by
  have hz : ∀ i ∈ I, |a i| ≠ 0 := by
    intro i hi h₀
    exact zero_ne_one ((Finset.prod_eq_zero hi h₀).symm.trans h)
  simp only [central, LinearMap.sum_apply, LinearMap.proj_apply, logDet]
  rw [← Complex.ofReal_sum, ← Real.log_prod hz, h, Real.log_one, Complex.ofReal_zero]

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The coefficients of the internal operator on a convergence
half-line. The product of the moving absolute determinants on
the derived Levi is one. -/
structure CentralIntegral (x : Fin r → ℝ) (I : Finset (Fin r)) (B : Ray → M →ₗ[ℂ] N) where
  Ω : Type
  measurable : MeasurableSpace Ω
  measure : @Measure Ω measurable
  det : Ω → Fin r → ℝ
  derived : ∀ z, ∏ i ∈ I, |det z i| = 1
  ζ : Dual ℂ (Fin r → ℂ)
  parameter : ℂ
  family : ℂ → ℂ → M →ₗ[ℂ] N
  value : ∀ t, B t = family (t.val : ℂ) parameter
  kernel : Dual ℂ N → ℝ → M → Ω → ℂ
  integral : letI := measurable
    ∀ (φ : Dual ℂ N) (v : ℂ) (s : ℝ), 0 < s → ∀ m, φ (family v s m) =
      ∫ z, Complex.exp ((exponent x + (s : ℂ) • ζ + v • central I)
        (logDet (det z))) * kernel φ s m z ∂measure
  meromorphic : ∀ (φ : Dual ℂ N) v m, MeromorphicOn (fun s ↦ φ (family v s m)) Set.univ
  regular : ∀ (φ : Dual ℂ N) (t : Ray) m,
    ContinuousAt (fun s ↦ φ (family (t.val : ℂ) s m)) parameter

variable {x : Fin r → ℝ} {I : Finset (Fin r)}

theorem CentralIntegral.constant {B : Ray → M →ₗ[ℂ] N}
    (F : CentralIntegral x I B) (t : Ray) : B t = B origin := by
  let _ := F.measurable
  let H := (central I).ker
  have h₀ : (central I).comp H.subtype = 0 := LinearMap.ext fun v ↦ v.property
  have hin (z) : logDet (F.det z) ∈ H.subtype.range :=
    ⟨⟨_, central_derived (F.derived z)⟩, rfl⟩
  rw [F.value, F.value]
  apply LinearMap.ext
  intro m
  apply (Module.Free.chooseBasis ℂ N).eval_injective
  apply LinearMap.ext
  intro φ
  have h := SectionThree.meromorphic_central_twist_operator_constant F.measure H.subtype
    (exponent x) F.ζ (central I) h₀ (fun z ↦ logDet (F.det z)) hin (F.kernel φ)
    (fun v s ↦ φ.comp (F.family v s)) (F.integral φ) (F.meromorphic φ)
    (t.val : ℂ) F.parameter (F.regular φ t)
    (by simpa only [origin, Complex.ofReal_zero, LinearMap.comp_apply] using! F.regular φ origin)
  simpa only [origin, Complex.ofReal_zero, LinearMap.comp_apply, Module.Dual.eval_apply] using
    LinearMap.congr_fun h m

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    {Y : Ray → Type} [∀ t, AddCommGroup (Y t)] [∀ t, Module ℂ (Y t)]

/-- The factorization before proving constancy of the internal map. -/
structure Intertwiners (x : Fin r → ℝ) (I : Finset (Fin r)) (τ : Representation ℂ K V)
    (η : ∀ t, Representation ℂ K (Y t)) (active sorting : ℝ → Branches) where
  source : Type
  [addM : AddCommGroup source]
  [spaceM : Module ℂ source]
  [finiteM : FiniteDimensional ℂ source]
  middle : Type
  [addN : AddCommGroup middle]
  [spaceN : Module ℂ middle]
  B : Ray → source →ₗ[ℂ] middle
  internal : CentralIntegral x I B
  operator : ∀ t : Ray, LongOperator τ (η t) (B t) (active t.val) (sorting t.val)

attribute [instance] Intertwiners.addM Intertwiners.spaceM Intertwiners.finiteM
  Intertwiners.addN Intertwiners.spaceN

def Intertwiners.fixed {τ : Representation ℂ K V} {η : ∀ t, Representation ℂ K (Y t)}
    {active sorting : ℝ → Branches} (F : Intertwiners x I τ η active sorting) :
    Factorization τ η active sorting where
  source := F.source
  middle := F.middle
  B := F.B origin
  operator t := by rw [← F.internal.constant t]; exact F.operator t

end ClassicalFPP.SectionSeven
