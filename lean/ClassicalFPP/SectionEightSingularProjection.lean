import ClassicalFPP.SectionEightSingularStabilizer
import ClassicalFPP.SectionEightComplementary

/-! Compression of the long operator at a singular end. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.PlaneOperators
open SectionNine Signed
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 2450
variable {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n
variable {x : Fin (n+1) → ℝ} (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)

/-- Remove the final plane only when both the last exponent and the
end constant vanish. -/
def omitSingularPlane (c : ℝ) (x : Fin (n+1) → ℝ) : Module.End ℝ (Fin (n+1) → ℝ) :=
  if c + x (Fin.last n) = 0 then endMap n 0 else LinearMap.id

theorem omitSingularPlane_zero (c : ℝ) (x y : I → ℝ) (h : c + x l = 0) :
    omitSingularPlane c x y l = 0 := by
  simp [omitSingularPlane,h,endMap_apply]

theorem omitSingularPlane_identity (c : ℝ) (x y : I → ℝ)
    (hy : c + x l = 0 → y l = 0) :
    omitSingularPlane c x y = y := by
  by_cases h : c + x l = 0
  · rw [omitSingularPlane,if_pos h,endMap_fixed _ (hy h)]
  rw [omitSingularPlane,if_neg h]
  rfl

include hx hn

theorem longest_singular_zero (h : c + x l = 0) (y : I → ℝ) :
    (canonical n hc 0).normalized (longest n) x y l = 0 := by
  have hd : act (longest n) label l < 0 := by
    rw [longest_act,Pi.neg_apply]
    exact neg_neg_of_pos (label_pos l)
  rw [(canonical n hc 0).last_comp _ hd x hx hn,LinearMap.comp_apply,
    longest_act,Pi.neg_apply,neg_neg]
  change endMap n (endScalar c 0 (x l)) _ l = 0
  simp [endMap_apply,endScalar,h]

private theorem longest_pair_omit (y z : I → ℝ) :
    euclidean n ((canonical n hc 0).normalized (longest n) x y) (omitSingularPlane c x z) =
      euclidean n ((canonical n hc 0).normalized (longest n) x y) z := by
  rw [euclidean_apply,euclidean_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c + x l = 0
  · by_cases hi : i = l
    · rw [hi,longest_singular_zero hc hx hn h y,zero_mul,zero_mul]
    rw [omitSingularPlane,if_pos h,endMap_apply,if_neg hi]
  rw [omitSingularPlane,if_neg h]
  rfl

/-- The quadratic form obtained by taking zero on the singular
end line is the compression of the quadratic form for any choice
of the end intertwiner. -/
theorem longest_compression (a : ℝ) (y z : I → ℝ) :
    euclidean n ((canonical n hc a).normalized (longest n) x (omitSingularPlane c x y))
      (omitSingularPlane c x z) =
    euclidean n ((canonical n hc 0).normalized (longest n) x y) z := by
  rw [independent_on_complement hc hx hn a 0 (omitSingularPlane_zero c x y),
    longest_pair_omit hc hx hn,
    (canonical n hc 0).longest_adjoint hc (canonical_end hc 0) x hx hn (omitSingularPlane c x y) z,
    longest_pair_omit hc hx hn,
    (canonical n hc 0).longest_adjoint hc (canonical_end hc 0) x hx hn z y]

end ClassicalFPP.SectionEight.PlaneOperators
