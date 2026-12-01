import ExtensionInference

/-! E07-1, the two arms of equal length with a rare side twig at each
interior vertex of the second arm. We use the arithmetic expansion of
Noble–Verity v4 (0.9). In this family every non-root vertex has unit
incoming length and no longer outgoing edge, so all its section weight
falls on its own local score. -/
noncomputable section
namespace TreeInference
open scoped BigOperators
open Filter

/-- On a section with two positive edges. Endpoint values give the
continuous limit while the number of crossing edges is held fixed. -/
def twoSection (a b : ℝ) : ℝ :=
  (Real.negMulLog (a/(a+b)) + Real.negMulLog (b/(a+b))) / Real.log 2

def threeSection (a b c : ℝ) : ℝ :=
  (Real.negMulLog (a/(a+b+c)) + Real.negMulLog (b/(a+b+c)) +
    Real.negMulLog (c/(a+b+c))) / Real.log 3

/-- At an interior level, the long first arm carries mass a. For a length
eta the second arm carries b on its path and c on its side twig. For the
remaining unit interval the twig has ended, leaving one outgoing edge. -/
def twigNumerator (a b c eta : ℝ) :=
  eta*(a*threeSection a b c + (b+c)*twoSection b c) + (1-eta)*(a*twoSection a b + b)

def twigMass (a b c eta : ℝ) :=
  eta*(a+b+c) + (1-eta)*(a+b)

/-- With k+1 twigs and height k+2, j is zero-based. The path just below
fork j carries all the rare tips farther down the arm. -/
def remainingTwigMass (k : ℕ) (j : Fin (k+1)) (b t : ℝ) :=
  (1-t)*b + ((k-j.val : ℕ) : ℝ)*(t/(k+1 : ℝ))

/-- Sum the two widths in every interior level and the first, unit-wide
binary section at the root. Here t is the total rare mass. -/
def twigScore (k : ℕ) (a b eta t : ℝ) :=
  let A := (1-t)*a
  let B := (1-t)*b + t
  let c := t/(k+1 : ℝ)
  ((A+B)*twoSection A B +
      ∑ j : Fin (k+1), twigNumerator A (remainingTwigMass k j b t) c eta) /
    ((A+B) + ∑ j : Fin (k+1), twigMass A (remainingTwigMass k j b t) c eta)

private theorem twoSection_limit {τ : Type*} {l : Filter τ} (a b : τ → ℝ) (A B : ℝ)
    (ha : Tendsto a l (nhds A)) (hb : Tendsto b l (nhds B)) (hn : A+B ≠ 0) :
    Tendsto (fun t => twoSection (a t) (b t)) l (nhds (twoSection A B)) := by
  have h := ha.add hb
  exact (((Real.continuous_negMulLog.tendsto _).comp (ha.div h hn)).add
    ((Real.continuous_negMulLog.tendsto _).comp (hb.div h hn))).div_const _

private theorem threeSection_limit {τ : Type*} {l : Filter τ} (a b c : τ → ℝ) (A B C : ℝ)
    (ha : Tendsto a l (nhds A)) (hb : Tendsto b l (nhds B)) (hc : Tendsto c l (nhds C))
    (hn : A+B+C ≠ 0) :
    Tendsto (fun t => threeSection (a t) (b t) (c t)) l (nhds (threeSection A B C)) := by
  have h := (ha.add hb).add hc
  exact ((((Real.continuous_negMulLog.tendsto _).comp (ha.div h hn)).add
    ((Real.continuous_negMulLog.tendsto _).comp (hb.div h hn))).add
    ((Real.continuous_negMulLog.tendsto _).comp (hc.div h hn))).div_const _

/-- Each regular section loses its twig mass independently at fixed k.
In particular the entropy on the vanishing twig and the long arm converges
even though the limiting local binary score will be recomputed as unary. -/
theorem twigScore_limit (k : ℕ) (a b eta : ℝ) (hb : 0 < b) (hab : a+b=1) :
    Tendsto (twigScore k a b eta) (nhds 0) (nhds (twigScore k a b eta 0)) := by
  let A := fun t : ℝ => (1-t)*a
  let B := fun t : ℝ => (1-t)*b+t
  let c := fun t : ℝ => t/(k+1 : ℝ)
  let v := fun (j : Fin (k+1)) (t : ℝ) => remainingTwigMass k j b t
  have hA : ContinuousAt A 0 := by dsimp [A]; fun_prop
  have hB : ContinuousAt B 0 := by dsimp [B]; fun_prop
  have hc : ContinuousAt c 0 := by dsimp [c]; fun_prop
  have hv (j) : ContinuousAt (v j) 0 := by dsimp [v, remainingTwigMass]; fun_prop
  have htop : ContinuousAt (fun t => twoSection (A t) (B t)) 0 :=
    twoSection_limit _ _ _ _ hA hB (by simp [A,B,hab])
  have hr (j) : ContinuousAt (fun t => twigNumerator (A t) (v j t) (c t) eta) 0 := by
    have h₂ : ContinuousAt (fun t => twoSection (A t) (v j t)) 0 :=
      twoSection_limit _ _ _ _ hA (hv _) (by simp [A,v,remainingTwigMass,hab])
    have h₃ : ContinuousAt (fun t => threeSection (A t) (v j t) (c t)) 0 :=
      threeSection_limit _ _ _ _ _ _ hA (hv _) hc (by simp [A,c,v,remainingTwigMass,hab])
    have hleaf : ContinuousAt (fun t => twoSection (v j t) (c t)) 0 :=
      twoSection_limit _ _ _ _ (hv _) hc (by simp [c,v,remainingTwigMass,hb.ne'])
    unfold twigNumerator
    fun_prop
  change ContinuousAt (fun t => ((A t+B t)*twoSection (A t) (B t) +
      ∑ j, twigNumerator (A t) (v j t) (c t) eta) /
    ((A t+B t) + ∑ j, twigMass (A t) (v j t) (c t) eta)) 0
  apply ContinuousAt.div
  · apply ContinuousAt.add ((hA.add hB).mul htop)
    exact tendsto_finset_sum _ (fun j _ => hr j)
  · unfold twigMass
    fun_prop
  · simp [A,B,c,v,twigMass,remainingTwigMass, hab]
    positivity

/-- Exact signed jump for this tree after first taking rare mass to zero.
The positive overlap term is retained, not replaced by an assumed bound. -/
theorem twig_jump_formula (k : ℕ) (a b eta : ℝ) (hb : 0 < b) (hab : a+b=1) :
    let g := binaryEntropy a / Real.log 2
    let f := (k+1 : ℝ)/(k+2 : ℝ)
    g - twigScore k a b eta 0 =
      -b*f*(1-g) + f*eta*(b + a*g*(1-Real.log 2 / Real.log 3)) := by
  dsimp only
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog' : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h₂ : twoSection a b = binaryEntropy a / Real.log 2 := by
    simp [twoSection, hab, binaryEntropy, show 1-a=b by linarith]
  have h₃ : threeSection a b 0 = (binaryEntropy a / Real.log 2)*(Real.log 2 / Real.log 3) := by
    simp [threeSection, hab, binaryEntropy, show 1-a=b by linarith]
    field_simp
  have hzero : twoSection b 0 = 0 := by simp [twoSection, hb.ne']
  simp only [twigScore, remainingTwigMass, sub_zero, one_mul, zero_div, mul_zero, add_zero,
    twigNumerator, twigMass, h₂, h₃, hzero, hab, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hk : (k:ℝ)+2 ≠ 0 := by positivity
  have he : 1 + ((k:ℝ)+1)*(eta+(1-eta)) = (k:ℝ)+2 := by ring
  rw [he]
  generalize binaryEntropy a / Real.log 2 = g
  generalize Real.log 2 / Real.log 3 = ratio
  rw [show b = 1-a by linarith]
  field_simp [hk]
  ring


/-- The common small branch proportion and twig length in the extremizing family. -/
def twigScale (k : ℕ) : ℝ := (1 / ((k:ℝ)+2))^2

private theorem twigScale_lt_one (k : ℕ) : twigScale k < 1 := by
  have hk : 1 < (k:ℝ)+2 := by have : 0 ≤ (k:ℝ) := Nat.cast_nonneg _; linarith
  have ht := (div_lt_one (by positivity : 0 < (k:ℝ)+2)).mpr hk
  have ht' : 0 < 1/((k:ℝ)+2) := by positivity
  unfold twigScale
  nlinarith [mul_pos ht' (sub_pos.mpr ht)]

/-- Exact signed changes of the section scores tend to -1 as the number
of rare twigs grows, after taking their total mass to zero at each k. -/
theorem twig_signed_jump_limit :
    Tendsto (fun k : ℕ => binaryEntropy (twigScale k) / Real.log 2 -
      twigScore k (twigScale k) (1-twigScale k) (twigScale k) 0) atTop (nhds (-1)) := by
  have hden : Tendsto (fun k : ℕ => (k:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hrec : Tendsto (fun k : ℕ => 1/((k:ℝ)+2)) atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero.comp hden
  have ha : Tendsto twigScale atTop (nhds 0) := by
    change Tendsto (fun k : ℕ => (1/((k:ℝ)+2))^2) atTop (nhds 0)
    simpa using hrec.pow 2
  have hb : Tendsto (fun k => 1-twigScale k) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ha
  have hg : Tendsto (fun k => binaryEntropy (twigScale k) / Real.log 2) atTop (nhds 0) := by
    simpa using ((binaryEntropy_continuous.tendsto 0).comp ha).div_const (Real.log 2)
  have hf : Tendsto (fun k : ℕ => ((k:ℝ)+1)/((k:ℝ)+2)) atTop (nhds 1) := by
    have hl := (tendsto_const_nhds (x := (1:ℝ))).sub hrec
    rw [sub_zero] at hl
    apply hl.congr
    intro k
    field_simp
    ring
  have hbase := (hb.neg.mul hf).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hg)
  have hcorr := (hf.mul ha).mul (hb.add ((ha.mul hg).mul_const (1-Real.log 2/Real.log 3)))
  have h := hbase.add hcorr
  simp only [neg_mul, one_mul, sub_zero, mul_one, mul_zero, zero_mul, add_zero] at h
  apply h.congr
  intro k
  simpa only [neg_mul] using (twig_jump_formula k (twigScale k) (1-twigScale k) (twigScale k)
    (sub_pos.mpr (twigScale_lt_one k)) (by ring)).symm

/-- For arbitrarily many twigs and arbitrarily small *positive* rare mass,
a finite pre-deletion score already witnesses a signed change below -1+δ. -/
theorem negative_jump_witness (δ : ℝ) (hδ : 0 < δ) (minTwigs : ℕ) (maxMass : ℝ)
    (hm : 0 < maxMass) :
    ∃ k : ℕ, minTwigs ≤ k ∧ ∃ t : ℝ, 0 < t ∧ t < min 1 maxMass ∧
      binaryEntropy (twigScale k)/Real.log 2 -
      twigScore k (twigScale k) (1-twigScale k) (twigScale k) t < -1+δ := by
  have hgood := twig_signed_jump_limit.eventually_lt (tendsto_const_nhds (x := -1+δ)) (by linarith)
  obtain ⟨k, hk, hclose⟩ := ((eventually_ge_atTop minTwigs).and hgood).exists
  refine ⟨k, hk, ?_⟩
  have hpre := twigScore_limit k (twigScale k) (1-twigScale k) (twigScale k)
    (sub_pos.mpr (twigScale_lt_one k)) (by ring)
  let g := binaryEntropy (twigScale k)/Real.log 2
  have he := ((tendsto_const_nhds (x := g)).sub hpre).eventually_lt
    (tendsto_const_nhds (x := -1+δ)) hclose
  have hg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      g - twigScore k (twigScale k) (1-twigScale k) (twigScale k) t < -1+δ :=
    he.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < min 1 maxMass :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (lt_min (by norm_num) hm))
  exact (hpos.and (hlt.and hg)).exists


/-- The extremal signed jump is a strict lower bound for every finite
member of the family (at its zero-mass boundary). -/
theorem finite_twig_jump_strict (k : ℕ) (a b eta : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a+b=1) (he : 0 ≤ eta) :
    -1 < binaryEntropy a / Real.log 2 - twigScore k a b eta 0 := by
  rw [twig_jump_formula k a b eta hb hab]
  let g := binaryEntropy a / Real.log 2
  let f := ((k:ℝ)+1)/((k:ℝ)+2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog' : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hκ : Real.log 2 / Real.log 3 ≤ 1 :=
    (div_le_one hlog').mpr (Real.log_le_log (by norm_num) (by norm_num))
  have hg : 0 ≤ g := by
    apply div_nonneg _ hlog.le
    exact add_nonneg (Real.negMulLog_nonneg ha (by linarith))
      (Real.negMulLog_nonneg (by linarith) (by linarith))
  have hf : 0 < f := by dsimp [f]; positivity
  have hf' : f < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hbf : b*f < 1 := calc
    b*f ≤ 1*f := mul_le_mul_of_nonneg_right (by linarith) hf.le
    _ < 1 := by simpa using hf'
  have hcorr : 0 ≤ f*eta*(b+a*g*(1-Real.log 2/Real.log 3)) :=
    mul_nonneg (mul_nonneg hf.le he) (add_nonneg hb.le
      (mul_nonneg (mul_nonneg ha hg) (sub_nonneg.mpr hκ)))
  change -1 < -b*f*(1-g) + _
  nlinarith [mul_nonneg (mul_nonneg hb.le hf.le) hg]

/-- The signed-jump infimum of the explicit finite family is -1. -/
theorem twig_signed_jump_glb :
    IsGLB (Set.range (fun k : ℕ => binaryEntropy (twigScale k) / Real.log 2 -
      twigScore k (twigScale k) (1-twigScale k) (twigScale k) 0)) (-1) := by
  constructor
  · rintro x ⟨k, rfl⟩
    have ha : 0 ≤ twigScale k := sq_nonneg _
    exact (finite_twig_jump_strict k _ _ _ ha (sub_pos.mpr (twigScale_lt_one k)) (by ring) ha).le
  · intro y hy
    exact ge_of_tendsto' twig_signed_jump_limit (fun k => hy ⟨k,rfl⟩)

end TreeInference
end
