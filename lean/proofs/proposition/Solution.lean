import Target

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux fuel a (e / 16) m
      let h2 := (h * h) % m
      let h4 := (h2 * h2) % m
      let h8 := (h4 * h4) % m
      let h16 := (h8 * h8) % m
      (h16 * (a ^ (e % 16) % m)) % m

private def powMod (a e m : ℕ) : ℕ := powModAux 11 a e m

private theorem sq_pow_mod (a k m : ℕ) :
    (a ^ k % m) * (a ^ k % m) % m = a ^ (k + k) % m := by
  rw [← Nat.mul_mod, ← Nat.pow_add]

private theorem powModAux_eq (a m : ℕ) :
    ∀ fuel e : ℕ, e < 16 ^ fuel → powModAux fuel a e m = a ^ e % m
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0; rfl
  | fuel + 1, e, he => by
    unfold powModAux
    split
    · next h0 => subst h0; rfl
    · next hne =>
      have hlt : e / 16 < 16 ^ fuel := by
        have h16 : 16 ^ (fuel + 1) = 16 * 16 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hih : powModAux fuel a (e / 16) m = a ^ (e / 16) % m :=
        powModAux_eq a m fuel (e / 16) hlt
      dsimp only
      rw [hih, sq_pow_mod, sq_pow_mod, sq_pow_mod, sq_pow_mod, ← Nat.mul_mod, ← Nat.pow_add]
      have hdiv :
          (((e / 16 + e / 16) + (e / 16 + e / 16)) + ((e / 16 + e / 16) + (e / 16 + e / 16))) +
          (((e / 16 + e / 16) + (e / 16 + e / 16)) + ((e / 16 + e / 16) + (e / 16 + e / 16))) +
          e % 16 = e := by omega
      rw [hdiv]

private theorem powMod_eq (a e m : ℕ) (he : e < 16 ^ 11) : powMod a e m = a ^ e % m :=
  powModAux_eq a m 11 e he

private def prodList : List ℕ → ℕ
  | [] => 1
  | q :: t => q * prodList t

private def allPrime : List ℕ → Prop
  | [] => True
  | q :: t => Nat.Prime q ∧ allPrime t

private def checkLucas (g p : ℕ) : List ℕ → Bool
  | [] => true
  | [q] => decide (powMod g ((p - 1) / q) p ≠ 1)
  | q :: q' :: t =>
    if q = q' then checkLucas g p (q' :: t)
    else decide (powMod g ((p - 1) / q) p ≠ 1) && checkLucas g p (q' :: t)

private theorem prime_of_dvd {p : ℕ} (hp : 2 ≤ p) (hall : ∀ d, d ∣ p → d = 1 ∨ d = p) :
    Nat.Prime p := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := Nat.isUnit_iff.mp hu
    omega
  · rcases hall a ⟨b, hab⟩ with h1 | hap
    · exact Or.inl (Nat.isUnit_iff.mpr h1)
    · subst hap
      have hpos : 0 < a := by omega
      have hmul : a * b = a * 1 := hab.symm.trans (Nat.mul_one a).symm
      have hb : b = 1 := Nat.eq_of_mul_eq_mul_left hpos hmul
      exact Or.inr (Nat.isUnit_iff.mpr hb)

private theorem dvd_of_dvd_prodList {r : ℕ} (hr : Nat.Prime r) :
    ∀ {qs : List ℕ}, allPrime qs → r ∣ prodList qs → r ∈ qs
  | [], _, hdvd => by
    have h1 : r ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    have h2 : 2 ≤ r := hr.two_le
    omega
  | q :: t, ⟨hq, ht⟩, hdvd => by
    rcases hr.dvd_mul.mp hdvd with hq' | ht'
    · rcases hq.eq_one_or_self_of_dvd r hq' with h1 | heq
      · exact absurd h1 hr.ne_one
      · subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem q (dvd_of_dvd_prodList hr ht ht')

private theorem checkLucas_spec {g p : ℕ} :
    ∀ {qs : List ℕ}, checkLucas g p qs = true → ∀ q ∈ qs, powMod g ((p - 1) / q) p ≠ 1
  | [], _, _, hmem => by cases hmem
  | [q], hchk, r, hmem => by
    have hr : r = q := by simpa using hmem
    subst hr
    exact of_decide_eq_true hchk
  | q :: q' :: t, hchk, r, hmem => by
    dsimp [checkLucas] at hchk
    split at hchk
    · next heq =>
      subst heq
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact checkLucas_spec hchk r List.mem_cons_self
      · exact checkLucas_spec hchk r htail
    · next hne =>
      have hpair : decide (powMod g ((p - 1) / q) p ≠ 1) = true ∧ checkLucas g p (q' :: t) = true := by
        simpa [Bool.and_eq_true] using hchk
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact of_decide_eq_true hpair.1
      · exact checkLucas_spec hpair.2 r htail

private theorem exists_prime_dvd {n : ℕ} (hn : 1 < n) : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : Nat.Prime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hnot : ¬ (∀ d, d ∣ n → d = 1 ∨ d = n) := by
        intro hall
        exact hp (prime_of_dvd (by omega) hall)
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        by_contra hnone
        apply hnot
        intro d hd
        by_contra hne
        exact hnone ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
      rcases hex with ⟨d, hdvd, hd1, hdn⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdlt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hdn
      have hdgt : 1 < d := by omega
      rcases ih d hdlt hdgt with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

private theorem pow_mul_mod_eq_one {g a k p : ℕ} (h : g ^ a % p = 1) (hp : 1 < p) :
    g ^ (a * k) % p = 1 := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hp]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, h, Nat.one_mul, Nat.mod_eq_of_lt hp]

private theorem pow_gcd_eq_one {g p : ℕ} (hp : 1 < p) :
    ∀ a b : ℕ, g ^ a % p = 1 → g ^ b % p = 1 → g ^ Nat.gcd a b % p = 1 := by
  intro a b
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    intro ha hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
      have hrem : g ^ (a % b) % p = 1 := by
        have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
        have h1 : g ^ (b * (a / b)) % p = 1 := pow_mul_mod_eq_one hb hp
        have h2 : (g ^ (b * (a / b)) * g ^ (a % b)) % p = 1 := by
          rw [← Nat.pow_add, ← hdiv]; exact ha
        rw [Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod] at h2
        exact h2
      have hstep : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hstep]
      exact ih (a % b) hlt b hb hrem

private theorem fin_surjective_of_injective :
    ∀ (n : ℕ) (f : Fin n → Fin n), Function.Injective f → Function.Surjective f
  | 0, _, _ => fun y => Fin.elim0 y
  | n + 1, f, hinj => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hfix : f last = last
    · let g : Fin n → Fin n := fun x =>
        ⟨(f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, by
          have hne : f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ last := by
            intro heq
            have hxeq : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (n + 1)) = last :=
              hinj (heq.trans hfix.symm)
            have : x.val = n := congrArg (fun z : Fin (n + 1) => z.val) hxeq
            omega
          have hlt := (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
          have hnev : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n := fun h =>
            hne (Fin.ext h)
          omega⟩
      have hginj : Function.Injective g := by
        intro x y hxy
        have hfv : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val =
            (f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val :=
          congrArg (fun z : Fin n => z.val) hxy
        have hfxy : f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
          Fin.ext hfv
        have hxeq : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (n + 1)) =
            ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ := hinj hfxy
        have hxv : x.val = y.val := congrArg (fun z : Fin (n + 1) => z.val) hxeq
        exact Fin.ext hxv
      have hgsurj := fin_surjective_of_injective n g hginj
      intro y
      by_cases hy : y = last
      · subst hy; exact ⟨last, hfix⟩
      · have hylt : y.val < n := by
          have : y.val ≠ n := fun h => hy (Fin.ext h)
          omega
        rcases hgsurj ⟨y.val, hylt⟩ with ⟨x, hx⟩
        have hxv : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = y.val :=
          congrArg (fun z : Fin n => z.val) hx
        exact ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, Fin.ext hxv⟩
    · let swap : Fin (n + 1) → Fin (n + 1) := fun z =>
        if z = f last then last else if z = last then f last else z
      have hswap_inv : ∀ z, swap (swap z) = z := by
        intro z
        dsimp [swap]
        by_cases h1 : z = f last
        · subst h1; simp [Ne.symm hfix]
        · by_cases h2 : z = last
          · subst h2; simp [h1]
          · simp [h1, h2]
      have hswap_inj : Function.Injective swap := fun a b hab => by
        have := congrArg swap hab
        rwa [hswap_inv, hswap_inv] at this
      let f' : Fin (n + 1) → Fin (n + 1) := fun x => swap (f x)
      have hf'_inj : Function.Injective f' := fun a b hab => hinj (hswap_inj hab)
      have hf'_fix : f' last = last := by dsimp [f', swap]; simp
      let g : Fin n → Fin n := fun x =>
        ⟨(f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, by
          have hne : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ last := by
            intro heq
            have hxeq : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (n + 1)) = last :=
              hf'_inj (heq.trans hf'_fix.symm)
            have : x.val = n := congrArg (fun z : Fin (n + 1) => z.val) hxeq
            omega
          have hlt := (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
          have hnev : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n := fun h =>
            hne (Fin.ext h)
          omega⟩
      have hginj : Function.Injective g := by
        intro x y hxy
        have hfv : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val =
            (f' ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val :=
          congrArg (fun z : Fin n => z.val) hxy
        have hfxy : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ =
            f' ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ := Fin.ext hfv
        have hxeq : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (n + 1)) =
            ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ := hf'_inj hfxy
        have hxv : x.val = y.val := congrArg (fun z : Fin (n + 1) => z.val) hxeq
        exact Fin.ext hxv
      have hgsurj := fin_surjective_of_injective n g hginj
      intro y
      let y' := swap y
      by_cases hy : y' = last
      · refine ⟨last, ?_⟩
        have h1 : swap (f last) = swap y := hf'_fix.trans hy.symm
        exact hswap_inj h1
      · have hylt : y'.val < n := by
          have : y'.val ≠ n := fun h => hy (Fin.ext h)
          omega
        rcases hgsurj ⟨y'.val, hylt⟩ with ⟨x, hx⟩
        refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
        have hxv : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = y'.val :=
          congrArg (fun z : Fin n => z.val) hx
        have h1 : swap (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) = swap y := Fin.ext hxv
        exact hswap_inj h1

private theorem lucas_prime (p g : ℕ) (qs : List ℕ)
    (hp : 1 < p)
    (hbound : p - 1 < 16 ^ 11)
    (hpow : powMod g (p - 1) p = 1)
    (hprod : prodList qs = p - 1)
    (hall : allPrime qs)
    (hchk : checkLucas g p qs = true) : Nat.Prime p := by
  have hgp : g ^ (p - 1) % p = 1 := by rw [← powMod_eq g (p - 1) p hbound]; exact hpow
  have hqspec := checkLucas_spec hchk
  have hnz : ∀ i : ℕ, i < p - 1 → g ^ i % p ≠ 0 := by
    intro i hi h0
    have hdvd : p ∣ g ^ i := Nat.dvd_of_mod_eq_zero h0
    have hdvd2 : p ∣ g ^ (p - 1) := by
      have : p - 1 = i + (p - 1 - i) := by omega
      rw [this, Nat.pow_add]
      exact Nat.dvd_mul_right_of_dvd hdvd _
    have hm : g ^ (p - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd2
    omega
  let f : Fin (p - 1) → Fin (p - 1) := fun i =>
    ⟨g ^ i.val % p - 1, by
      have h1 := hnz i.val i.isLt
      have h2 := Nat.mod_lt (g ^ i.val) (by omega : 0 < p)
      omega⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : g ^ i.val % p - 1 = g ^ j.val % p - 1 := congrArg Fin.val hij
    have hni := hnz i.val i.isLt
    have hnj := hnz j.val j.isLt
    have hmod : g ^ i.val % p = g ^ j.val % p := by omega
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    have hdiff : ∀ a b : ℕ, a < b → b < p - 1 → g ^ a % p = g ^ b % p → False := by
      intro a b hab hbp heq
      let d := b - a
      have hdpos : 0 < d := by omega
      have hdlt : d < p - 1 := by omega
      have hgd : g ^ d % p = 1 := by
        have hmul : (g ^ a * g ^ (p - 1 - a)) % p = (g ^ b * g ^ (p - 1 - a)) % p := by
          rw [Nat.mul_mod, heq, ← Nat.mul_mod]
        have hlhs : a + (p - 1 - a) = p - 1 := by omega
        have hrhs : b + (p - 1 - a) = (p - 1) + d := by omega
        rw [← Nat.pow_add, hlhs, hgp, ← Nat.pow_add, hrhs, Nat.pow_add, Nat.mul_mod, hgp,
          Nat.one_mul, Nat.mod_mod] at hmul
        exact hmul.symm
      let m := Nat.gcd d (p - 1)
      have hgm : g ^ m % p = 1 := pow_gcd_eq_one hp d (p - 1) hgd hgp
      have hmdvd : m ∣ p - 1 := Nat.gcd_dvd_right d (p - 1)
      have hmle : m ≤ d := Nat.gcd_le_left (p - 1) hdpos
      have hmlt : m < p - 1 := by omega
      let t := (p - 1) / m
      have hmt : m * t = p - 1 := Nat.mul_div_cancel' hmdvd
      have htgt : 1 < t := by
        by_contra htle
        have : t ≤ 1 := by omega
        have : m * t ≤ m * 1 := Nat.mul_le_mul_left m this
        omega
      rcases exists_prime_dvd htgt with ⟨r, hrp, hrdvd⟩
      have hrp1 : r ∣ p - 1 := Nat.dvd_trans hrdvd ⟨m, by rw [Nat.mul_comm]; exact hmt.symm⟩
      have hrmem : r ∈ qs := dvd_of_dvd_prodList hrp hall (by rwa [hprod])
      rcases hrdvd with ⟨u, hu⟩
      have hdiv_r : (p - 1) / r = m * u := by
        have h1 : p - 1 = r * (m * u) := by
          rw [← hmt, hu, Nat.mul_left_comm]
        rw [h1, Nat.mul_div_right _ hrp.pos]
      have hbad : g ^ ((p - 1) / r) % p = 1 := by
        rw [hdiv_r]
        exact pow_mul_mod_eq_one hgm hp
      have hne1 := hqspec r hrmem
      have hrb : (p - 1) / r < 16 ^ 11 := Nat.lt_of_le_of_lt (Nat.div_le_self (p - 1) r) hbound
      rw [powMod_eq g ((p - 1) / r) p hrb] at hne1
      exact hne1 hbad
    rcases hlt_or with h1 | h2
    · exact hdiff i.val j.val h1 j.isLt hmod
    · exact hdiff j.val i.val h2 i.isLt hmod.symm
  have hfsurj := fin_surjective_of_injective (p - 1) f hfinj
  refine prime_of_dvd (by omega) (fun d hdvd => ?_)
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdlt : d < p := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hdp
      have hdgt : 1 < d := by omega
      rcases hfsurj ⟨d - 1, by omega⟩ with ⟨i, hi⟩
      have hgi_mod : g ^ i.val % p = d := by
        have hv : g ^ i.val % p - 1 = d - 1 := congrArg Fin.val hi
        have hni := hnz i.val i.isLt
        omega
      have hd_dvd_gi : d ∣ g ^ i.val := by
        have hdiv : g ^ i.val = p * (g ^ i.val / p) + g ^ i.val % p := (Nat.div_add_mod _ _).symm
        rw [hdiv, hgi_mod]
        exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdvd _) (Nat.dvd_refl d)
      have hd_dvd_gp : d ∣ g ^ (p - 1) := by
        have hle : i.val ≤ p - 1 := Nat.le_of_lt i.isLt
        have hsp : p - 1 = i.val + (p - 1 - i.val) := by omega
        rw [hsp, Nat.pow_add]
        exact Nat.dvd_mul_right_of_dvd hd_dvd_gi _
      have h1 : g ^ (p - 1) = p * (g ^ (p - 1) / p) + 1 := by
        have := (Nat.div_add_mod (g ^ (p - 1)) p).symm
        rwa [hgp] at this
      have hd_dvd_1 : d ∣ 1 := by
        have hsub := Nat.dvd_sub hd_dvd_gp (Nat.dvd_mul_right_of_dvd hdvd (g ^ (p - 1) / p))
        have hsub_eq : g ^ (p - 1) - p * (g ^ (p - 1) / p) = 1 := by omega
        rwa [hsub_eq] at hsub
      have := Nat.le_of_dvd (by decide) hd_dvd_1
      omega

private theorem small_prime (p : ℕ) (hp : 2 ≤ p)
    (h : ∀ d : ℕ, d < p → 2 ≤ d → p % d ≠ 0) : Nat.Prime p := by
  refine prime_of_dvd hp (fun d hdvd => ?_)
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdlt : d < p := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hdp
      exact h d hdlt (by omega) (Nat.mod_eq_zero_of_dvd hdvd)

private theorem not_prime_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    ¬ Nat.Prime n := by
  intro hp
  have hdvd : a ∣ n := ⟨b, h.symm⟩
  rcases hp.eq_one_or_self_of_dvd a hdvd with h1 | h2
  · omega
  · have hpos : 0 < n := hp.pos
    have hmul : n * b = n * 1 := by
      calc n * b = a * b := by rw [h2]
        _ = n := h
        _ = n * 1 := (Nat.mul_one n).symm
    have : b = 1 := Nat.eq_of_mul_eq_mul_left hpos hmul
    omega

private theorem kstep_yes {x q : ℕ} (h : x ^ 2 + x + 1 = 3 * q) (hp : Nat.Prime q) :
    karttunenStep x := by
  refine ⟨⟨q, h⟩, ?_⟩
  rw [h, Nat.mul_div_right q (by decide)]
  exact hp

private theorem kstep_no_mod {x : ℕ} (h : (x ^ 2 + x + 1) % 3 ≠ 0) : ¬ karttunenStep x := by
  intro hs
  exact h (Nat.mod_eq_zero_of_dvd hs.1)

private theorem kstep_no_comp {x q : ℕ} (h : x ^ 2 + x + 1 = 3 * q) (hnp : ¬ Nat.Prime q) :
    ¬ karttunenStep x := by
  intro hs
  have hp := hs.2
  rw [h, Nat.mul_div_right q (by decide)] at hp
  exact hnp hp

private theorem run0 {n : ℕ} (h0 : ¬ karttunenStep n) : karttunenRun n 0 :=
  ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), h0⟩

private theorem run1 {n : ℕ} (h0 : karttunenStep n)
    (h1 : ¬ karttunenStep (karttunenValue n 1)) : karttunenRun n 1 := by
  refine ⟨fun j hj => ?_, h1⟩
  have : j = 0 := by omega
  subst this; exact h0

private theorem run2 {n : ℕ} (h0 : karttunenStep n)
    (h1 : karttunenStep (karttunenValue n 1))
    (h2 : ¬ karttunenStep (karttunenValue n 2)) : karttunenRun n 2 := by
  refine ⟨fun j hj => ?_, h2⟩
  match j with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => omega

private theorem run3 {n : ℕ} (h0 : karttunenStep n)
    (h1 : karttunenStep (karttunenValue n 1))
    (h2 : karttunenStep (karttunenValue n 2))
    (h3 : ¬ karttunenStep (karttunenValue n 3)) : karttunenRun n 3 := by
  refine ⟨fun j hj => ?_, h3⟩
  match j with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

private theorem run4 {n : ℕ} (h0 : karttunenStep n)
    (h1 : karttunenStep (karttunenValue n 1))
    (h2 : karttunenStep (karttunenValue n 2))
    (h3 : karttunenStep (karttunenValue n 3))
    (h4 : ¬ karttunenStep (karttunenValue n 4)) : karttunenRun n 4 := by
  refine ⟨fun j hj => ?_, h4⟩
  match j with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => omega

private def allRuns : ℕ → List ℕ → Prop
  | _, [] => True
  | n, k :: t => karttunenRun n k ∧ allRuns (n + 1) t

private theorem allRuns_get : ∀ (l : List ℕ) (base i : ℕ) (hi : i < l.length),
    allRuns base l → karttunenRun (base + i) (l.get ⟨i, hi⟩)
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, ⟨h0, _⟩ => h0
  | _ :: t, base, i + 1, hi, ⟨_, ht⟩ => by
    have h1 := allRuns_get t (base + 1) i (Nat.lt_of_succ_lt_succ hi) ht
    have h2 : base + 1 + i = base + (i + 1) := by omega
    rw [← h2]
    exact h1

private theorem prime_2 : Nat.Prime 2 := small_prime 2 (by decide) (by decide)
private theorem prime_3 : Nat.Prime 3 := small_prime 3 (by decide) (by decide)
private theorem prime_5 : Nat.Prime 5 := small_prime 5 (by decide) (by decide)
private theorem prime_7 : Nat.Prime 7 := small_prime 7 (by decide) (by decide)
private theorem prime_11 : Nat.Prime 11 := small_prime 11 (by decide) (by decide)
private theorem prime_13 : Nat.Prime 13 := small_prime 13 (by decide) (by decide)
private theorem prime_17 : Nat.Prime 17 := small_prime 17 (by decide) (by decide)
private theorem prime_19 : Nat.Prime 19 := small_prime 19 (by decide) (by decide)
private theorem prime_23 : Nat.Prime 23 := small_prime 23 (by decide) (by decide)
private theorem prime_29 : Nat.Prime 29 := small_prime 29 (by decide) (by decide)
private theorem prime_31 : Nat.Prime 31 := small_prime 31 (by decide) (by decide)
private theorem prime_37 : Nat.Prime 37 := small_prime 37 (by decide) (by decide)
private theorem prime_43 : Nat.Prime 43 := small_prime 43 (by decide) (by decide)
private theorem prime_61 : Nat.Prime 61 := small_prime 61 (by decide) (by decide)
private theorem prime_79 : Nat.Prime 79 := small_prime 79 (by decide) (by decide)
private theorem prime_127 : Nat.Prime 127 :=
  lucas_prime 127 3 [2, 3, 3, 7] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, True.intro⟩⟩⟩⟩ rfl
private theorem prime_151 : Nat.Prime 151 :=
  lucas_prime 151 6 [2, 3, 5, 5] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, True.intro⟩⟩⟩⟩ rfl
private theorem prime_251 : Nat.Prime 251 :=
  lucas_prime 251 6 [2, 5, 5, 5] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_5, True.intro⟩⟩⟩⟩ rfl
private theorem prime_271 : Nat.Prime 271 :=
  lucas_prime 271 6 [2, 3, 3, 3, 5] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, True.intro⟩⟩⟩⟩⟩ rfl
private theorem prime_331 : Nat.Prime 331 :=
  lucas_prime 331 3 [2, 3, 5, 11] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_11, True.intro⟩⟩⟩⟩ rfl
private theorem prime_397 : Nat.Prime 397 :=
  lucas_prime 397 5 [2, 2, 3, 3, 11] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_11, True.intro⟩⟩⟩⟩⟩ rfl
private theorem prime_547 : Nat.Prime 547 :=
  lucas_prime 547 2 [2, 3, 7, 13] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_13, True.intro⟩⟩⟩⟩ rfl
private theorem prime_631 : Nat.Prime 631 :=
  lucas_prime 631 3 [2, 3, 3, 5, 7] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, True.intro⟩⟩⟩⟩⟩ rfl
private theorem prime_919 : Nat.Prime 919 :=
  lucas_prime 919 7 [2, 3, 3, 3, 17] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_17, True.intro⟩⟩⟩⟩⟩ rfl
private theorem prime_1657 : Nat.Prime 1657 :=
  lucas_prime 1657 11 [2, 2, 2, 3, 3, 23] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_23, True.intro⟩⟩⟩⟩⟩⟩ rfl
private theorem prime_1801 : Nat.Prime 1801 :=
  lucas_prime 1801 11 [2, 2, 2, 3, 3, 5, 5] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_5, True.intro⟩⟩⟩⟩⟩⟩⟩ rfl
private theorem prime_1951 : Nat.Prime 1951 :=
  lucas_prime 1951 3 [2, 3, 5, 5, 13] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_13, True.intro⟩⟩⟩⟩⟩ rfl
private theorem prime_2269 : Nat.Prime 2269 :=
  lucas_prime 2269 2 [2, 2, 3, 3, 3, 3, 7] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_7, True.intro⟩⟩⟩⟩⟩⟩⟩ rfl
private theorem prime_2437 : Nat.Prime 2437 :=
  lucas_prime 2437 2 [2, 2, 3, 7, 29] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_29, True.intro⟩⟩⟩⟩⟩ rfl
private theorem prime_2791 : Nat.Prime 2791 :=
  lucas_prime 2791 6 [2, 3, 3, 5, 31] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_31, True.intro⟩⟩⟩⟩⟩ rfl
private theorem prime_3169 : Nat.Prime 3169 :=
  lucas_prime 3169 7 [2, 2, 2, 2, 2, 3, 3, 11] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_11, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ rfl
private theorem prime_3571 : Nat.Prime 3571 :=
  lucas_prime 3571 2 [2, 3, 5, 7, 17] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_17, True.intro⟩⟩⟩⟩⟩ rfl
private theorem prime_4519 : Nat.Prime 4519 :=
  lucas_prime 4519 3 [2, 3, 3, 251] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_251, True.intro⟩⟩⟩⟩ rfl
private theorem prime_5419 : Nat.Prime 5419 :=
  lucas_prime 5419 3 [2, 3, 3, 7, 43] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_43, True.intro⟩⟩⟩⟩⟩ rfl
private theorem prime_8191 : Nat.Prime 8191 :=
  lucas_prime 8191 17 [2, 3, 3, 5, 7, 13] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_13, True.intro⟩⟩⟩⟩⟩⟩ rfl
private theorem prime_24571 : Nat.Prime 24571 :=
  lucas_prime 24571 7 [2, 3, 3, 3, 5, 7, 13] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_13, True.intro⟩⟩⟩⟩⟩⟩⟩ rfl
private theorem prime_915769 : Nat.Prime 915769 :=
  lucas_prime 915769 11 [2, 2, 2, 3, 3, 7, 23, 79] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_23, ⟨prime_79, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ rfl
private theorem prime_1980469 : Nat.Prime 1980469 :=
  lucas_prime 1980469 2 [2, 2, 3, 3, 7, 29, 271] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_29, ⟨prime_271, True.intro⟩⟩⟩⟩⟩⟩⟩ rfl
private theorem prime_3348577 : Nat.Prime 3348577 :=
  lucas_prime 3348577 13 [2, 2, 2, 2, 2, 3, 3, 7, 11, 151] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_11, ⟨prime_151, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ rfl
private theorem prime_201252871 : Nat.Prime 201252871 :=
  lucas_prime 201252871 33 [2, 3, 3, 3, 5, 7, 13, 8191] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_13, ⟨prime_8191, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ rfl
private theorem prime_3737657091169 : Nat.Prime 3737657091169 :=
  lucas_prime 3737657091169 37 [2, 2, 2, 2, 2, 3, 3, 7, 11, 13, 19, 151, 4519] (by decide) (by decide) rfl rfl ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_11, ⟨prime_13, ⟨prime_19, ⟨prime_151, ⟨prime_4519, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ rfl

private theorem not_prime_1 : ¬ Nat.Prime 1 := Nat.not_prime_one
private theorem not_prime_91 : ¬ Nat.Prime 91 := not_prime_of_mul (a := 7) (b := 13) (by decide) (by decide) rfl
private theorem not_prime_169 : ¬ Nat.Prime 169 := not_prime_of_mul (a := 13) (b := 13) (by decide) (by decide) rfl
private theorem not_prime_217 : ¬ Nat.Prime 217 := not_prime_of_mul (a := 7) (b := 31) (by decide) (by decide) rfl
private theorem not_prime_469 : ¬ Nat.Prime 469 := not_prime_of_mul (a := 7) (b := 67) (by decide) (by decide) rfl
private theorem not_prime_721 : ¬ Nat.Prime 721 := not_prime_of_mul (a := 7) (b := 103) (by decide) (by decide) rfl
private theorem not_prime_817 : ¬ Nat.Prime 817 := not_prime_of_mul (a := 19) (b := 43) (by decide) (by decide) rfl
private theorem not_prime_1027 : ¬ Nat.Prime 1027 := not_prime_of_mul (a := 13) (b := 79) (by decide) (by decide) rfl
private theorem not_prime_1141 : ¬ Nat.Prime 1141 := not_prime_of_mul (a := 7) (b := 163) (by decide) (by decide) rfl
private theorem not_prime_1261 : ¬ Nat.Prime 1261 := not_prime_of_mul (a := 13) (b := 97) (by decide) (by decide) rfl
private theorem not_prime_1387 : ¬ Nat.Prime 1387 := not_prime_of_mul (a := 19) (b := 73) (by decide) (by decide) rfl
private theorem not_prime_1519 : ¬ Nat.Prime 1519 := not_prime_of_mul (a := 7) (b := 217) (by decide) (by decide) rfl
private theorem not_prime_2107 : ¬ Nat.Prime 2107 := not_prime_of_mul (a := 7) (b := 301) (by decide) (by decide) rfl
private theorem not_prime_2611 : ¬ Nat.Prime 2611 := not_prime_of_mul (a := 7) (b := 373) (by decide) (by decide) rfl
private theorem not_prime_2977 : ¬ Nat.Prime 2977 := not_prime_of_mul (a := 13) (b := 229) (by decide) (by decide) rfl
private theorem not_prime_3367 : ¬ Nat.Prime 3367 := not_prime_of_mul (a := 7) (b := 481) (by decide) (by decide) rfl
private theorem not_prime_36631 : ¬ Nat.Prime 36631 := not_prime_of_mul (a := 7) (b := 5233) (by decide) (by decide) rfl
private theorem not_prime_52669 : ¬ Nat.Prime 52669 := not_prime_of_mul (a := 31) (b := 1699) (by decide) (by decide) rfl
private theorem not_prime_99919 : ¬ Nat.Prime 99919 := not_prime_of_mul (a := 163) (b := 613) (by decide) (by decide) rfl
private theorem not_prime_132931 : ¬ Nat.Prime 132931 := not_prime_of_mul (a := 307) (b := 433) (by decide) (by decide) rfl
private theorem not_prime_281827 : ¬ Nat.Prime 281827 := not_prime_of_mul (a := 7) (b := 40261) (by decide) (by decide) rfl
private theorem not_prime_1081801 : ¬ Nat.Prime 1081801 := not_prime_of_mul (a := 7) (b := 154543) (by decide) (by decide) rfl
private theorem not_prime_1269451 : ¬ Nat.Prime 1269451 := not_prime_of_mul (a := 79) (b := 16069) (by decide) (by decide) rfl
private theorem not_prime_1716877 : ¬ Nat.Prime 1716877 := not_prime_of_mul (a := 223) (b := 7699) (by decide) (by decide) rfl
private theorem not_prime_2597491 : ¬ Nat.Prime 2597491 := not_prime_of_mul (a := 13) (b := 199807) (by decide) (by decide) rfl
private theorem not_prime_4251871 : ¬ Nat.Prime 4251871 := not_prime_of_mul (a := 13) (b := 327067) (by decide) (by decide) rfl
private theorem not_prime_9790327 : ¬ Nat.Prime 9790327 := not_prime_of_mul (a := 31) (b := 315817) (by decide) (by decide) rfl
private theorem not_prime_279544592377 : ¬ Nat.Prime 279544592377 := not_prime_of_mul (a := 19) (b := 14712873283) (by decide) (by decide) rfl
private theorem not_prime_1307419813477 : ¬ Nat.Prime 1307419813477 := not_prime_of_mul (a := 1831) (b := 714046867) (by decide) (by decide) rfl
private theorem not_prime_13500906095665171 : ¬ Nat.Prime 13500906095665171 := not_prime_of_mul (a := 19) (b := 710574005035009) (by decide) (by decide) rfl
private theorem not_prime_4656693510389882678292577 : ¬ Nat.Prime 4656693510389882678292577 := not_prime_of_mul (a := 181) (b := 25727588455192721979517) (by decide) (by decide) rfl

private theorem case_0 : karttunenRun 0 0 := run0 (kstep_no_mod (by decide))
private theorem case_1 : karttunenRun 1 0 := run0 (kstep_no_comp (q := 1) rfl not_prime_1)
private theorem case_2 : karttunenRun 2 0 := run0 (kstep_no_mod (by decide))
private theorem case_3 : karttunenRun 3 0 := run0 (kstep_no_mod (by decide))
private theorem case_4 : karttunenRun 4 4 := run4 (kstep_yes (q := 7) rfl prime_7) (kstep_yes (q := 19) rfl prime_19) (kstep_yes (q := 127) rfl prime_127) (kstep_yes (q := 5419) rfl prime_5419) (kstep_no_comp (q := 9790327) rfl not_prime_9790327)
private theorem case_5 : karttunenRun 5 0 := run0 (kstep_no_mod (by decide))
private theorem case_6 : karttunenRun 6 0 := run0 (kstep_no_mod (by decide))
private theorem case_7 : karttunenRun 7 3 := run3 (kstep_yes (q := 19) rfl prime_19) (kstep_yes (q := 127) rfl prime_127) (kstep_yes (q := 5419) rfl prime_5419) (kstep_no_comp (q := 9790327) rfl not_prime_9790327)
private theorem case_8 : karttunenRun 8 0 := run0 (kstep_no_mod (by decide))
private theorem case_9 : karttunenRun 9 0 := run0 (kstep_no_mod (by decide))
private theorem case_10 : karttunenRun 10 1 := run1 (kstep_yes (q := 37) rfl prime_37) (kstep_no_comp (q := 469) rfl not_prime_469)
private theorem case_11 : karttunenRun 11 0 := run0 (kstep_no_mod (by decide))
private theorem case_12 : karttunenRun 12 0 := run0 (kstep_no_mod (by decide))
private theorem case_13 : karttunenRun 13 1 := run1 (kstep_yes (q := 61) rfl prime_61) (kstep_no_comp (q := 1261) rfl not_prime_1261)
private theorem case_14 : karttunenRun 14 0 := run0 (kstep_no_mod (by decide))
private theorem case_15 : karttunenRun 15 0 := run0 (kstep_no_mod (by decide))
private theorem case_16 : karttunenRun 16 0 := run0 (kstep_no_comp (q := 91) rfl not_prime_91)
private theorem case_17 : karttunenRun 17 0 := run0 (kstep_no_mod (by decide))
private theorem case_18 : karttunenRun 18 0 := run0 (kstep_no_mod (by decide))
private theorem case_19 : karttunenRun 19 2 := run2 (kstep_yes (q := 127) rfl prime_127) (kstep_yes (q := 5419) rfl prime_5419) (kstep_no_comp (q := 9790327) rfl not_prime_9790327)
private theorem case_20 : karttunenRun 20 0 := run0 (kstep_no_mod (by decide))
private theorem case_21 : karttunenRun 21 0 := run0 (kstep_no_mod (by decide))
private theorem case_22 : karttunenRun 22 0 := run0 (kstep_no_comp (q := 169) rfl not_prime_169)
private theorem case_23 : karttunenRun 23 0 := run0 (kstep_no_mod (by decide))
private theorem case_24 : karttunenRun 24 0 := run0 (kstep_no_mod (by decide))
private theorem case_25 : karttunenRun 25 0 := run0 (kstep_no_comp (q := 217) rfl not_prime_217)
private theorem case_26 : karttunenRun 26 0 := run0 (kstep_no_mod (by decide))
private theorem case_27 : karttunenRun 27 0 := run0 (kstep_no_mod (by decide))
private theorem case_28 : karttunenRun 28 3 := run3 (kstep_yes (q := 271) rfl prime_271) (kstep_yes (q := 24571) rfl prime_24571) (kstep_yes (q := 201252871) rfl prime_201252871) (kstep_no_comp (q := 13500906095665171) rfl not_prime_13500906095665171)
private theorem case_29 : karttunenRun 29 0 := run0 (kstep_no_mod (by decide))
private theorem case_30 : karttunenRun 30 0 := run0 (kstep_no_mod (by decide))
private theorem case_31 : karttunenRun 31 1 := run1 (kstep_yes (q := 331) rfl prime_331) (kstep_no_comp (q := 36631) rfl not_prime_36631)
private theorem case_32 : karttunenRun 32 0 := run0 (kstep_no_mod (by decide))
private theorem case_33 : karttunenRun 33 0 := run0 (kstep_no_mod (by decide))
private theorem case_34 : karttunenRun 34 1 := run1 (kstep_yes (q := 397) rfl prime_397) (kstep_no_comp (q := 52669) rfl not_prime_52669)
private theorem case_35 : karttunenRun 35 0 := run0 (kstep_no_mod (by decide))
private theorem case_36 : karttunenRun 36 0 := run0 (kstep_no_mod (by decide))
private theorem case_37 : karttunenRun 37 0 := run0 (kstep_no_comp (q := 469) rfl not_prime_469)
private theorem case_38 : karttunenRun 38 0 := run0 (kstep_no_mod (by decide))
private theorem case_39 : karttunenRun 39 0 := run0 (kstep_no_mod (by decide))
private theorem case_40 : karttunenRun 40 1 := run1 (kstep_yes (q := 547) rfl prime_547) (kstep_no_comp (q := 99919) rfl not_prime_99919)
private theorem case_41 : karttunenRun 41 0 := run0 (kstep_no_mod (by decide))
private theorem case_42 : karttunenRun 42 0 := run0 (kstep_no_mod (by decide))
private theorem case_43 : karttunenRun 43 1 := run1 (kstep_yes (q := 631) rfl prime_631) (kstep_no_comp (q := 132931) rfl not_prime_132931)
private theorem case_44 : karttunenRun 44 0 := run0 (kstep_no_mod (by decide))
private theorem case_45 : karttunenRun 45 0 := run0 (kstep_no_mod (by decide))
private theorem case_46 : karttunenRun 46 0 := run0 (kstep_no_comp (q := 721) rfl not_prime_721)
private theorem case_47 : karttunenRun 47 0 := run0 (kstep_no_mod (by decide))
private theorem case_48 : karttunenRun 48 0 := run0 (kstep_no_mod (by decide))
private theorem case_49 : karttunenRun 49 0 := run0 (kstep_no_comp (q := 817) rfl not_prime_817)
private theorem case_50 : karttunenRun 50 0 := run0 (kstep_no_mod (by decide))
private theorem case_51 : karttunenRun 51 0 := run0 (kstep_no_mod (by decide))
private theorem case_52 : karttunenRun 52 1 := run1 (kstep_yes (q := 919) rfl prime_919) (kstep_no_comp (q := 281827) rfl not_prime_281827)
private theorem case_53 : karttunenRun 53 0 := run0 (kstep_no_mod (by decide))
private theorem case_54 : karttunenRun 54 0 := run0 (kstep_no_mod (by decide))
private theorem case_55 : karttunenRun 55 0 := run0 (kstep_no_comp (q := 1027) rfl not_prime_1027)
private theorem case_56 : karttunenRun 56 0 := run0 (kstep_no_mod (by decide))
private theorem case_57 : karttunenRun 57 0 := run0 (kstep_no_mod (by decide))
private theorem case_58 : karttunenRun 58 0 := run0 (kstep_no_comp (q := 1141) rfl not_prime_1141)
private theorem case_59 : karttunenRun 59 0 := run0 (kstep_no_mod (by decide))
private theorem case_60 : karttunenRun 60 0 := run0 (kstep_no_mod (by decide))
private theorem case_61 : karttunenRun 61 0 := run0 (kstep_no_comp (q := 1261) rfl not_prime_1261)
private theorem case_62 : karttunenRun 62 0 := run0 (kstep_no_mod (by decide))
private theorem case_63 : karttunenRun 63 0 := run0 (kstep_no_mod (by decide))
private theorem case_64 : karttunenRun 64 0 := run0 (kstep_no_comp (q := 1387) rfl not_prime_1387)
private theorem case_65 : karttunenRun 65 0 := run0 (kstep_no_mod (by decide))
private theorem case_66 : karttunenRun 66 0 := run0 (kstep_no_mod (by decide))
private theorem case_67 : karttunenRun 67 0 := run0 (kstep_no_comp (q := 1519) rfl not_prime_1519)
private theorem case_68 : karttunenRun 68 0 := run0 (kstep_no_mod (by decide))
private theorem case_69 : karttunenRun 69 0 := run0 (kstep_no_mod (by decide))
private theorem case_70 : karttunenRun 70 2 := run2 (kstep_yes (q := 1657) rfl prime_1657) (kstep_yes (q := 915769) rfl prime_915769) (kstep_no_comp (q := 279544592377) rfl not_prime_279544592377)
private theorem case_71 : karttunenRun 71 0 := run0 (kstep_no_mod (by decide))
private theorem case_72 : karttunenRun 72 0 := run0 (kstep_no_mod (by decide))
private theorem case_73 : karttunenRun 73 1 := run1 (kstep_yes (q := 1801) rfl prime_1801) (kstep_no_comp (q := 1081801) rfl not_prime_1081801)
private theorem case_74 : karttunenRun 74 0 := run0 (kstep_no_mod (by decide))
private theorem case_75 : karttunenRun 75 0 := run0 (kstep_no_mod (by decide))
private theorem case_76 : karttunenRun 76 1 := run1 (kstep_yes (q := 1951) rfl prime_1951) (kstep_no_comp (q := 1269451) rfl not_prime_1269451)
private theorem case_77 : karttunenRun 77 0 := run0 (kstep_no_mod (by decide))
private theorem case_78 : karttunenRun 78 0 := run0 (kstep_no_mod (by decide))
private theorem case_79 : karttunenRun 79 0 := run0 (kstep_no_comp (q := 2107) rfl not_prime_2107)
private theorem case_80 : karttunenRun 80 0 := run0 (kstep_no_mod (by decide))
private theorem case_81 : karttunenRun 81 0 := run0 (kstep_no_mod (by decide))
private theorem case_82 : karttunenRun 82 1 := run1 (kstep_yes (q := 2269) rfl prime_2269) (kstep_no_comp (q := 1716877) rfl not_prime_1716877)
private theorem case_83 : karttunenRun 83 0 := run0 (kstep_no_mod (by decide))
private theorem case_84 : karttunenRun 84 0 := run0 (kstep_no_mod (by decide))
private theorem case_85 : karttunenRun 85 2 := run2 (kstep_yes (q := 2437) rfl prime_2437) (kstep_yes (q := 1980469) rfl prime_1980469) (kstep_no_comp (q := 1307419813477) rfl not_prime_1307419813477)
private theorem case_86 : karttunenRun 86 0 := run0 (kstep_no_mod (by decide))
private theorem case_87 : karttunenRun 87 0 := run0 (kstep_no_mod (by decide))
private theorem case_88 : karttunenRun 88 0 := run0 (kstep_no_comp (q := 2611) rfl not_prime_2611)
private theorem case_89 : karttunenRun 89 0 := run0 (kstep_no_mod (by decide))
private theorem case_90 : karttunenRun 90 0 := run0 (kstep_no_mod (by decide))
private theorem case_91 : karttunenRun 91 1 := run1 (kstep_yes (q := 2791) rfl prime_2791) (kstep_no_comp (q := 2597491) rfl not_prime_2597491)
private theorem case_92 : karttunenRun 92 0 := run0 (kstep_no_mod (by decide))
private theorem case_93 : karttunenRun 93 0 := run0 (kstep_no_mod (by decide))
private theorem case_94 : karttunenRun 94 0 := run0 (kstep_no_comp (q := 2977) rfl not_prime_2977)
private theorem case_95 : karttunenRun 95 0 := run0 (kstep_no_mod (by decide))
private theorem case_96 : karttunenRun 96 0 := run0 (kstep_no_mod (by decide))
private theorem case_97 : karttunenRun 97 3 := run3 (kstep_yes (q := 3169) rfl prime_3169) (kstep_yes (q := 3348577) rfl prime_3348577) (kstep_yes (q := 3737657091169) rfl prime_3737657091169) (kstep_no_comp (q := 4656693510389882678292577) rfl not_prime_4656693510389882678292577)
private theorem case_98 : karttunenRun 98 0 := run0 (kstep_no_mod (by decide))
private theorem case_99 : karttunenRun 99 0 := run0 (kstep_no_mod (by decide))
private theorem case_100 : karttunenRun 100 0 := run0 (kstep_no_comp (q := 3367) rfl not_prime_3367)
private theorem case_101 : karttunenRun 101 0 := run0 (kstep_no_mod (by decide))
private theorem case_102 : karttunenRun 102 0 := run0 (kstep_no_mod (by decide))
private theorem case_103 : karttunenRun 103 1 := run1 (kstep_yes (q := 3571) rfl prime_3571) (kstep_no_comp (q := 4251871) rfl not_prime_4251871)
private theorem case_104 : karttunenRun 104 0 := run0 (kstep_no_mod (by decide))
private theorem case_105 : karttunenRun 105 0 := run0 (kstep_no_mod (by decide))

private theorem all_cases : allRuns 0 karttunenEntries :=
  ⟨case_0, ⟨case_1, ⟨case_2, ⟨case_3, ⟨case_4, ⟨case_5, ⟨case_6, ⟨case_7, ⟨case_8, ⟨case_9, ⟨case_10, ⟨case_11, ⟨case_12, ⟨case_13, ⟨case_14, ⟨case_15, ⟨case_16, ⟨case_17, ⟨case_18, ⟨case_19, ⟨case_20, ⟨case_21, ⟨case_22, ⟨case_23, ⟨case_24, ⟨case_25, ⟨case_26, ⟨case_27, ⟨case_28, ⟨case_29, ⟨case_30, ⟨case_31, ⟨case_32, ⟨case_33, ⟨case_34, ⟨case_35, ⟨case_36, ⟨case_37, ⟨case_38, ⟨case_39, ⟨case_40, ⟨case_41, ⟨case_42, ⟨case_43, ⟨case_44, ⟨case_45, ⟨case_46, ⟨case_47, ⟨case_48, ⟨case_49, ⟨case_50, ⟨case_51, ⟨case_52, ⟨case_53, ⟨case_54, ⟨case_55, ⟨case_56, ⟨case_57, ⟨case_58, ⟨case_59, ⟨case_60, ⟨case_61, ⟨case_62, ⟨case_63, ⟨case_64, ⟨case_65, ⟨case_66, ⟨case_67, ⟨case_68, ⟨case_69, ⟨case_70, ⟨case_71, ⟨case_72, ⟨case_73, ⟨case_74, ⟨case_75, ⟨case_76, ⟨case_77, ⟨case_78, ⟨case_79, ⟨case_80, ⟨case_81, ⟨case_82, ⟨case_83, ⟨case_84, ⟨case_85, ⟨case_86, ⟨case_87, ⟨case_88, ⟨case_89, ⟨case_90, ⟨case_91, ⟨case_92, ⟨case_93, ⟨case_94, ⟨case_95, ⟨case_96, ⟨case_97, ⟨case_98, ⟨case_99, ⟨case_100, ⟨case_101, ⟨case_102, ⟨case_103, ⟨case_104, ⟨case_105, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem wishpool_solution : wishpool_target_prop :=
  ⟨rfl, fun ⟨i, hi⟩ => by
    have h := allRuns_get karttunenEntries 0 i hi all_cases
    simpa using h⟩
