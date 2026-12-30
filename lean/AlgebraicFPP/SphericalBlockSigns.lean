import AlgebraicFPP.SphericalSubquotient
import AlgebraicFPP.SphericalRankOne
import AlgebraicFPP.SphericalBlockTrace
import AlgebraicFPP.SphericalLemma

/-! Signs for spherical series with a block upper triangular parabolic. -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

open RationalComodule SectionTen WithConv
local notation "σ₀" => Equiv.refl (Fin (n+1))
open CompactMultiplicity
open scoped ComplexConjugate
variable [FiniteDimensional ℂ l] {J : HC.{0} R.pair} (Γ : PairConjugation P)
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K]

open SectionFour SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A spherical subquotient has opposite signs on the trivial
and traceless types if some pair of adjacent exponents is separated
by more than the restricted root multiplicity. -/
theorem spherical_block_signs
    {M : Subgroup R.K} (V : S → GK.{0} R.pair)
    (F : ∀ σ, CompactInduction R M (V σ))
    (a : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ))
    (ha : ∀ w, ∑ j, a w j = 0)
    (hm : ∀ m ∈ M, ∀ w, a (R.action τ.action m w) = a w)
    (q : LieSubalgebra ℂ l) (δ : q → I → ℂ)
    (he : ∀ σ (Z : q) x, (F σ).value ((V σ).lieAction Z.val x) =
      normalizedExponent d ν σ (δ Z) * (F σ).value x)
    (D : (Fin τ.dim → ℂ) → l)
    (hD : ∀ k w, R.pair.adjoint k (D w) = D (R.action τ.action k w))
    (b : (Fin τ.dim → ℂ) → q) (hb : ∀ w, δ (b w) = a w)
    (hk : ∀ w, ∃ Y : R.pair.group.Lie, D w = (b w).val + R.pair.embedding Y)
    (hdiag : ∀ v : Diagonal n, ∃ w, ∀ j, a w j = (v.val j : ℂ))
    (p : K →* Points (ℂ ⊗[ℝ] A)) (hc : ∀ a, Continuous fun k ↦ (p k).ofConv a)
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, Γ.coordinate.point (p k) = p k)
    (t : TraceCoordinates P q) {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    (φ : q →ₗ⁅ℂ⁆ Matrix (I × T) (I × T) ℂ) (hφ : Function.Injective φ)
    (hl : ∀ Z (i j : I × T), j.1 < i.1 → φ Z i j = 0)
    (hu : ∀ i j : I × T, i.1 ≤ j.1 → ∃ Z, φ Z = Matrix.single i j 1)
    (hd : d = (Fintype.card T : ℝ)^2) (hδ : ∀ Z, δ Z = blockAverage (φ Z))
    (hr : ∀ Z : q, ∃ Z' : q, Γ.lie Z.val = Z'.val ∧ ∀ j, δ Z' j = conj (δ Z j))
    (hn : ∀ x y : I, ∃ k : R.K, Γ.coordinate.point (R.pointsEquiv k) = R.pointsEquiv k ∧
      ∀ i w, a w (Equiv.swap x y i) = a (R.action τ.action k w) i)
    (hf : ∀ σ i, Falls σ i →
      HasBlockFunctional (F (exchange σ i)) τ a i q (fun U ↦ normalizedExponent d ν σ (δ U)))
    (hgen : ∀ (v : Diagonal n)
      (f : (R.action τ.action).IntertwiningMap (V σ₀).compactAction),
      (∀ w, (F σ₀).value (f w) = traceFunctional a v w) →
        ∀ w, f w ∈ cyclicSpace (V σ₀).lieAction (F σ₀).spherical)
    (hsub : J.obj.IsSubquotient (V σ₀))
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) (hν : Antitone ν)
    (hw : ∀ j, ν (Fin.rev j) = -ν j) :
    ∃ M : SphericalComparison R Γ J (trivialRationalCompactType A) τ ν d,
      (∃ r : ℝ, r ≠ 0 ∧ M.form = pairFormRealScale H r) ∧
      ∀ i : Fin n, d < ν i.castSucc - ν i.succ →
        ∃ u : (trivialRationalCompactType A).isotypic (inCoordinates R J).coaction,
        ∃ v : τ.isotypic (inCoordinates R J).coaction,
          (H.toForm u u).re * (H.toForm v v).re < 0 := by
  let E := SphericalInduction.functionPicture V F a ha hm q δ he D hD b hb hk hdiag
  let χ (U : q) := normalizedExponent d ν Fin.revPerm (δ U)
  have hval (σ : S) (v : (V σ).V) : E.evaluation σ v = (F σ).value v := by
    change (1 : Points (ℂ ⊗[ℝ] A)).ofConv ((F σ).embed v) =
      (R.pointsEquiv 1).ofConv ((F σ).embed v)
    rw [map_one]
  have hpos : 0 < d := by
    rw [hd]
    positivity
  suffices hcomp : ∃ M : SphericalComparison R Γ J (trivialRationalCompactType A) τ ν d,
      ∃ r : ℝ, r ≠ 0 ∧ M.form = pairFormRealScale H r by
    obtain ⟨M,r,hr',he'⟩ := hcomp
    exact ⟨M,⟨r,hr',he'⟩,fun i hi ↦ M.signs_of_scale H he' hw hν i hi⟩
  refine E.subquotient_comparison Γ p hc hsep hp q t χ ?_ ?_ ?_ ?_ (F σ₀).finite_multiplicities hsub hs ?_ H hH hpos hν
  · intro U v
    obtain ⟨U',heq,hc'⟩ := hr U
    change E.evaluation Fin.revPerm ((V Fin.revPerm).lieAction (Γ.lie U.val) v) = _
    rw [heq,hval,he,normalizedExponent_conj d ν Fin.revPerm hc',hval]
  · intro U w
    have hsum : χ U + normalizedExponent d ν σ₀ (δ U) =
        LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) := by
      unfold χ
      rw [hδ]
      exact normalizedExponent_trace φ hφ hl hu hw hd U
    change E.evaluation σ₀ ((V σ₀).lieAction U.val w) = _
    rw [hval,he,hval,← hsum,add_sub_cancel_left]
  · intro x y
    obtain ⟨k,hk',heq⟩ := hn x y
    refine ⟨k,hk',fun j w ↦ ?_⟩
    change traceFunctional a (diagonalUnit (Equiv.swap x y j)) w =
      traceFunctional a (diagonalUnit j) (R.action τ.action k w)
    rw [traceFunctional_unit a ha,traceFunctional_unit a ha,heq]
  · exact fun σ j hj ↦ rankOne_operator V F a ha hm q δ he D hD b hb hk hdiag
      (CompactInduction.parabolic_compact_sum R t) σ j (hf σ j hj)
  · intro v w
    refine hgen v _ ?_ w
    intro y
    exact (F σ₀).value_coefficient τ.action (traceFunctional a v)
      (fun m h x ↦ traceFunctional_fixed a v _ _ (hm m h x)) y

end SectionNine
end ClassicalFPP
