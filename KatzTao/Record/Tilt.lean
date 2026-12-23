module

public import KatzTao.Record.NonShannonCuts

@[expose] public section
/-! An asymmetric refinement of the four-variable inequalities.
The copy pattern and mask order are those of NonShannonCuts.
The last two inputs to the base certificate use E₄ and E₂₂. -/
noncomputable section
namespace C3b.Tilt
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
universe u
variable {Ω α β γ δ : Type u}

def tilt (k a b c ab ac bc abc ad bd abd cd : ℝ) : ℝ :=
  poly k a b c ab ac bc abc ad bd abd cd +
    1076/285 * (ac+bc-c-abc) - 8/95 * (ab+bc-b-abc)

def T (k : ℕ) (P : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :=
  tilt k (ent P A) (ent P B) (ent P C) (ent P fun x => (A x,B x))
    (ent P fun x => (A x,C x)) (ent P fun x => (B x,C x)) (ent P fun x => (A x,B x,C x))
    (ent P fun x => (A x,D x)) (ent P fun x => (B x,D x)) (ent P fun x => (A x,B x,D x))
    (ent P fun x => (C x,D x))

private theorem account (h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h28 h30 h31 h33 h34 h35 h36 h37 h38 h39 h46 h47 h48 h49 h50 h51 h52 h54 h55 h62 h63 h64 h65 h66 h67 h68 h69 h71 h74 h75 h79 h80 h81 h83 h84 h85 h86 h87 h95 h96 h98 h100 h102 h112 h114 h118 h119 h126 h127 h128 h129 h130 h132 h133 h134 h136 h137 h138 h139 h140 h141 h142 h143 h144 h145 h147 h148 h149 h150 h151 h157 h158 h159 h160 h162 h164 h165 h176 h178 h180 h181 h182 h183 h190 h191 h215 h247 h254 h255 : ℝ)
    (r0 : h54 + h15 - h6 - h63 = 0)
    (r3 : h50 - h11 = 0)
    (r4 : h48 - h9 = 0)
    (r6 : h36 - h12 = 0)
    (r7 : h34 - h10 = 0)
    (r9 : h22 - h7 = 0)
    (r10 : h20 - h5 = 0)
    (r11 : h18 - h3 = 0)
    (r12 : h16 - h1 = 0)
    (r13 : h85 + h63 - h21 - h127 = 0)
    (r14 : h85 - h23 = 0)
    (r15 : h84 - h22 = 0)
    (r16 : h81 - h19 = 0)
    (r17 : h80 - h18 = 0)
    (r18 : h69 - h7 = 0)
    (r19 : h68 - h6 = 0)
    (r20 : h65 - h3 = 0)
    (r21 : h64 - h2 = 0)
    (r22 : h147 + h127 - h19 - h255 = 0)
    (r23 : h147 - h83 = 0)
    (r25 : h145 - h81 = 0)
    (r26 : h144 - h80 = 0)
    (r28 : h130 - h66 = 0)
    (r29 : h129 - h65 = 0)
    (r30 : h128 - h64 = 0)
    (r57 : 0 ≤ h181 + h182 - h180 - h183)
    (r65 : 0 ≤ h149 + h150 - h148 - h151)
    (r68 : 0 ≤ h137 + h138 - h136 - h139)
    (r93 : 0 ≤ h37 + h38 - h36 - h39)
    (r153 : 0 ≤ h51 + h54 - h50 - h55)
    (r252 : 0 ≤ h165 + h180 - h164 - h181)
    (r262 : 0 ≤ h129 + h144 - h128 - h145)
    (r279 : 0 ≤ h47 + h62 - h46 - h63)
    (r283 : 0 ≤ h39 + h54 - h38 - h55)
    (r292 : 0 ≤ h5 + h20 - h4 - h21)
    (r324 : 0 ≤ h133 + h164 - h132 - h165)
    (r331 : 0 ≤ h87 + h118 - h86 - h119)
    (r347 : 0 ≤ h23 + h54 - h22 - h55)
    (r350 : 0 ≤ h17 + h48 - h16 - h49)
    (r351 : 0 ≤ h15 + h46 - h14 - h47)
    (r357 : 0 ≤ h3 + h34 - h2 - h35)
    (r423 : 0 ≤ h127 + h254 - h126 - h255)
    (r638 : 0 ≤ h162 + h176 - h160 - h178)
    (r639 : 0 ≤ h143 + h157 - h141 - h159)
    (r644 : 0 ≤ h134 + h148 - h132 - h150)
    (r654 : 0 ≤ h98 + h112 - h96 - h114)
    (r669 : 0 ≤ h35 + h49 - h33 - h51)
    (r672 : 0 ≤ h14 + h28 - h12 - h30)
    (r788 : 0 ≤ h38 + h100 - h36 - h102)
    (r796 : 0 ≤ h22 + h84 - h20 - h86)
    (r803 : 0 ≤ h7 + h69 - h5 - h71)
    (r844 : 0 ≤ h54 + h180 - h52 - h182)
    (r864 : 0 ≤ h14 + h140 - h12 - h142)
    (r902 : 0 ≤ h132 + h136 - h128 - h140)
    (r979 : 0 ≤ h71 + h83 - h67 - h87)
    (r1030 : 0 ≤ h132 + h160 - h128 - h164)
    (r1046 : 0 ≤ h68 + h96 - h64 - h100)
    (r1061 : 0 ≤ h5 + h33 - h1 - h37)
    (r1100 : 0 ≤ h54 + h114 - h50 - h118)
    (r1119 : 0 ≤ h15 + h75 - h11 - h79)
    (r1164 : 0 ≤ h54 + h178 - h50 - h182)
    (r1181 : 0 ≤ h21 + h145 - h17 - h149)
    (r1183 : 0 ≤ h15 + h139 - h11 - h143)
    (r1216 : 0 ≤ h142 + h150 - h134 - h158)
    (r1217 : 0 ≤ h141 + h149 - h133 - h157)
    (r1231 : 0 ≤ h79 + h87 - h71 - h95)
    (r1239 : 0 ≤ h47 + h55 - h39 - h63)
    (r1247 : 0 ≤ h15 + h23 - h7 - h31)
    (r1271 : 0 ≤ h159 + h183 - h151 - h191)
    (r1272 : 0 ≤ h158 + h182 - h150 - h190)
    (r1287 : 0 ≤ h95 + h119 - h87 - h127)
    (r1304 : 0 ≤ h30 + h54 - h22 - h62)
    (r1311 : 0 ≤ h15 + h39 - h7 - h47)
    (r1367 : 0 ≤ h31 + h87 - h23 - h95)
    (r1380 : 0 ≤ h10 + h66 - h2 - h74)
    (r1383 : 0 ≤ h127 + h247 - h119 - h255)
    (r1444 : 0 ≤ h10 + h130 - h2 - h138)
    (r1445 : 0 ≤ h9 + h129 - h1 - h137)
    (r1552 : 0 ≤ h54 + h102 - h38 - h118)
    (r1618 : 0 ≤ h52 + h164 - h36 - h180)
    (r1680 : 0 ≤ h54 + h86 - h22 - h118)
    (r1686 : 0 ≤ h48 + h80 - h16 - h112)
    (r1700 : 0 ≤ h34 + h66 - h2 - h98)
    (r1711 : 0 ≤ h119 + h215 - h87 - h247)
    (r1750 : 0 ≤ h48 + h144 - h16 - h176)
    (r1764 : 0 ≤ h34 + h130 - h2 - h162)
    (r1767 : 0 ≤ h127 + h191 - h63 - h255)
    (r1768 : 0 ≤ h126 + h190 - h62 - h254)
    (r1807 : 0 ≤ h87 + h151 - h23 - h215)
    (z4 : 0 ≤ poly 4 h1 h2 h4 h3 h5 h6 h7 h9 h10 h11 h12)
    (z22 : 0 ≤ poly 22 h1 h66 h20 h67 h21 h86 h87 h9 h74 h75 h28) :
    0 ≤ 570 * tilt 3 h1 h2 h4 h3 h5 h6 h7 h9 h10 h11 h12 := by
  unfold tilt
  unfold poly at z4 z22 ⊢
  linear_combination
    8704 * r0 - 1283 * r3 + 1283 * r4 - 1283 * r6 + 1283 * r7
    - 3762 * r9 + 2662 * r10 + 2383 * r11 - 1283 * r12 + 3208 * r13
    - 3208 * r14 + 1188 * r15 - 1100 * r16 + 2383 * r17 + 1012 * r18
    + 458 * r19 + 1925 * r20 - 2658 * r21 + 1100 * r22 - 1100 * r23
    - 1100 * r25 + 1925 * r26 + 550 * r28 + 1925 * r29 - 2200 * r30
    + 275 * r57 + 275 * r65 + 275 * r68 + 550 * r93 + 550 * r153
    + 275 * r252 + 1650 * r262 + 363 * r279 + 550 * r283 + 4858 * r292
    + 275 * r324 + 3208 * r331 + 3758 * r347 + 550 * r350 + 363 * r351
    + 550 * r357 + 275 * r423 + 275 * r638 + 275 * r639 + 275 * r644
    + 458 * r654 + 550 * r669 + 88 * r672 + 458 * r788 + 1188 * r796
    + 1012 * r803 + 275 * r844 + 275 * r864 + 275 * r902 + 1100 * r979
    + 275 * r1030 + 458 * r1046 + 550 * r1061 + 458 * r1100 + 88 * r1119
    + 275 * r1164 + 550 * r1181 + 275 * r1183 + 275 * r1216 + 275 * r1217
    + 88 * r1231 + 4858 * r1239 + 3120 * r1247 + 275 * r1271 + 275 * r1272
    + 3208 * r1287 + 88 * r1304 + 4858 * r1311 + 3120 * r1367 + 88 * r1380
    + 550 * r1383 + 275 * r1444 + 275 * r1445 + 458 * r1552 + 275 * r1618
    + 2292 * r1680 + 458 * r1686 + 458 * r1700 + 550 * r1711 + 275 * r1750
    + 275 * r1764 + 275 * r1767 + 275 * r1768 + 550 * r1807 + 4 * z22
    + 16 * z4

theorem base (P0 : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    0 ≤ T 3 P0 A B C D := by
  obtain ⟨P1,c1⟩ := exists_cond_copy P0 (fun x => (B x,C x))
  obtain ⟨P2,c2⟩ := exists_cond_copy P1 (fun x => (A x.1,C x.1,A x.2))
  obtain ⟨P3,c3⟩ := exists_cond_copy P2 (fun x => (A x.1.1,B x.1.1,A x.1.2))
  let h1 := ent P0 (fun x => (A x))
  let h2 := ent P0 (fun x => (B x))
  let h3 := ent P0 (fun x => (A x,B x))
  let h4 := ent P0 (fun x => (C x))
  let h5 := ent P0 (fun x => (A x,C x))
  let h6 := ent P0 (fun x => (B x,C x))
  let h7 := ent P0 (fun x => (A x,B x,C x))
  let h9 := ent P0 (fun x => (A x,D x))
  let h10 := ent P0 (fun x => (B x,D x))
  let h11 := ent P0 (fun x => (A x,B x,D x))
  let h12 := ent P0 (fun x => (C x,D x))
  let h14 := ent P0 (fun x => (B x,C x,D x))
  let h15 := ent P0 (fun x => (A x,B x,C x,D x))
  let h16 := ent P1 (fun x => (A x.2))
  let h17 := ent P1 (fun x => (A x.1,A x.2))
  let h18 := ent P1 (fun x => (B x.1,A x.2))
  let h19 := ent P1 (fun x => (A x.1,B x.1,A x.2))
  let h20 := ent P1 (fun x => (C x.1,A x.2))
  let h21 := ent P1 (fun x => (A x.1,C x.1,A x.2))
  let h22 := ent P1 (fun x => (B x.1,C x.1,A x.2))
  let h23 := ent P1 (fun x => (A x.1,B x.1,C x.1,A x.2))
  let h28 := ent P1 (fun x => (C x.1,D x.1,A x.2))
  let h30 := ent P1 (fun x => (B x.1,C x.1,D x.1,A x.2))
  let h31 := ent P1 (fun x => (A x.1,B x.1,C x.1,D x.1,A x.2))
  let h33 := ent P1 (fun x => (A x.1,D x.2))
  let h34 := ent P1 (fun x => (B x.1,D x.2))
  let h35 := ent P1 (fun x => (A x.1,B x.1,D x.2))
  let h36 := ent P1 (fun x => (C x.1,D x.2))
  let h37 := ent P1 (fun x => (A x.1,C x.1,D x.2))
  let h38 := ent P1 (fun x => (B x.1,C x.1,D x.2))
  let h39 := ent P1 (fun x => (A x.1,B x.1,C x.1,D x.2))
  let h46 := ent P1 (fun x => (B x.1,C x.1,D x.1,D x.2))
  let h47 := ent P1 (fun x => (A x.1,B x.1,C x.1,D x.1,D x.2))
  let h48 := ent P1 (fun x => (A x.2,D x.2))
  let h49 := ent P1 (fun x => (A x.1,A x.2,D x.2))
  let h50 := ent P1 (fun x => (B x.1,A x.2,D x.2))
  let h51 := ent P1 (fun x => (A x.1,B x.1,A x.2,D x.2))
  let h52 := ent P1 (fun x => (C x.1,A x.2,D x.2))
  let h54 := ent P1 (fun x => (B x.1,C x.1,A x.2,D x.2))
  let h55 := ent P1 (fun x => (A x.1,B x.1,C x.1,A x.2,D x.2))
  let h62 := ent P1 (fun x => (B x.1,C x.1,D x.1,A x.2,D x.2))
  let h63 := ent P1 (fun x => (A x.1,B x.1,C x.1,D x.1,A x.2,D x.2))
  let h64 := ent P2 (fun x => (B x.2.1))
  let h65 := ent P2 (fun x => (A x.1.1,B x.2.1))
  let h66 := ent P2 (fun x => (B x.1.1,B x.2.1))
  let h67 := ent P2 (fun x => (A x.1.1,B x.1.1,B x.2.1))
  let h68 := ent P2 (fun x => (C x.1.1,B x.2.1))
  let h69 := ent P2 (fun x => (A x.1.1,C x.1.1,B x.2.1))
  let h71 := ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1,B x.2.1))
  let h74 := ent P2 (fun x => (B x.1.1,D x.1.1,B x.2.1))
  let h75 := ent P2 (fun x => (A x.1.1,B x.1.1,D x.1.1,B x.2.1))
  let h79 := ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1,D x.1.1,B x.2.1))
  let h80 := ent P2 (fun x => (A x.1.2,B x.2.1))
  let h81 := ent P2 (fun x => (A x.1.1,A x.1.2,B x.2.1))
  let h83 := ent P2 (fun x => (A x.1.1,B x.1.1,A x.1.2,B x.2.1))
  let h84 := ent P2 (fun x => (C x.1.1,A x.1.2,B x.2.1))
  let h85 := ent P2 (fun x => (A x.1.1,C x.1.1,A x.1.2,B x.2.1))
  let h86 := ent P2 (fun x => (B x.1.1,C x.1.1,A x.1.2,B x.2.1))
  let h87 := ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1,A x.1.2,B x.2.1))
  let h95 := ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1,D x.1.1,A x.1.2,B x.2.1))
  let h96 := ent P2 (fun x => (D x.1.2,B x.2.1))
  let h98 := ent P2 (fun x => (B x.1.1,D x.1.2,B x.2.1))
  let h100 := ent P2 (fun x => (C x.1.1,D x.1.2,B x.2.1))
  let h102 := ent P2 (fun x => (B x.1.1,C x.1.1,D x.1.2,B x.2.1))
  let h112 := ent P2 (fun x => (A x.1.2,D x.1.2,B x.2.1))
  let h114 := ent P2 (fun x => (B x.1.1,A x.1.2,D x.1.2,B x.2.1))
  let h118 := ent P2 (fun x => (B x.1.1,C x.1.1,A x.1.2,D x.1.2,B x.2.1))
  let h119 := ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1,A x.1.2,D x.1.2,B x.2.1))
  let h126 := ent P2 (fun x => (B x.1.1,C x.1.1,D x.1.1,A x.1.2,D x.1.2,B x.2.1))
  let h127 := ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1,D x.1.1,A x.1.2,D x.1.2,B x.2.1))
  let h128 := ent P3 (fun x => (B x.2.2.1))
  let h129 := ent P3 (fun x => (A x.1.1.1,B x.2.2.1))
  let h130 := ent P3 (fun x => (B x.1.1.1,B x.2.2.1))
  let h132 := ent P3 (fun x => (C x.1.1.1,B x.2.2.1))
  let h133 := ent P3 (fun x => (A x.1.1.1,C x.1.1.1,B x.2.2.1))
  let h134 := ent P3 (fun x => (B x.1.1.1,C x.1.1.1,B x.2.2.1))
  let h136 := ent P3 (fun x => (D x.1.1.1,B x.2.2.1))
  let h137 := ent P3 (fun x => (A x.1.1.1,D x.1.1.1,B x.2.2.1))
  let h138 := ent P3 (fun x => (B x.1.1.1,D x.1.1.1,B x.2.2.1))
  let h139 := ent P3 (fun x => (A x.1.1.1,B x.1.1.1,D x.1.1.1,B x.2.2.1))
  let h140 := ent P3 (fun x => (C x.1.1.1,D x.1.1.1,B x.2.2.1))
  let h141 := ent P3 (fun x => (A x.1.1.1,C x.1.1.1,D x.1.1.1,B x.2.2.1))
  let h142 := ent P3 (fun x => (B x.1.1.1,C x.1.1.1,D x.1.1.1,B x.2.2.1))
  let h143 := ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,D x.1.1.1,B x.2.2.1))
  let h144 := ent P3 (fun x => (A x.1.1.2,B x.2.2.1))
  let h145 := ent P3 (fun x => (A x.1.1.1,A x.1.1.2,B x.2.2.1))
  let h147 := ent P3 (fun x => (A x.1.1.1,B x.1.1.1,A x.1.1.2,B x.2.2.1))
  let h148 := ent P3 (fun x => (C x.1.1.1,A x.1.1.2,B x.2.2.1))
  let h149 := ent P3 (fun x => (A x.1.1.1,C x.1.1.1,A x.1.1.2,B x.2.2.1))
  let h150 := ent P3 (fun x => (B x.1.1.1,C x.1.1.1,A x.1.1.2,B x.2.2.1))
  let h151 := ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,A x.1.1.2,B x.2.2.1))
  let h157 := ent P3 (fun x => (A x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,B x.2.2.1))
  let h158 := ent P3 (fun x => (B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,B x.2.2.1))
  let h159 := ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,B x.2.2.1))
  let h160 := ent P3 (fun x => (D x.1.1.2,B x.2.2.1))
  let h162 := ent P3 (fun x => (B x.1.1.1,D x.1.1.2,B x.2.2.1))
  let h164 := ent P3 (fun x => (C x.1.1.1,D x.1.1.2,B x.2.2.1))
  let h165 := ent P3 (fun x => (A x.1.1.1,C x.1.1.1,D x.1.1.2,B x.2.2.1))
  let h176 := ent P3 (fun x => (A x.1.1.2,D x.1.1.2,B x.2.2.1))
  let h178 := ent P3 (fun x => (B x.1.1.1,A x.1.1.2,D x.1.1.2,B x.2.2.1))
  let h180 := ent P3 (fun x => (C x.1.1.1,A x.1.1.2,D x.1.1.2,B x.2.2.1))
  let h181 := ent P3 (fun x => (A x.1.1.1,C x.1.1.1,A x.1.1.2,D x.1.1.2,B x.2.2.1))
  let h182 := ent P3 (fun x => (B x.1.1.1,C x.1.1.1,A x.1.1.2,D x.1.1.2,B x.2.2.1))
  let h183 := ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,A x.1.1.2,D x.1.1.2,B x.2.2.1))
  let h190 := ent P3 (fun x => (B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,D x.1.1.2,B x.2.2.1))
  let h191 := ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,D x.1.1.2,B x.2.2.1))
  let h215 := ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,A x.1.1.2,B x.1.2.1,B x.2.2.1))
  let h247 := ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,A x.1.1.2,D x.1.1.2,B x.1.2.1,B x.2.2.1))
  let h254 := ent P3 (fun x => (B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,D x.1.1.2,B x.1.2.1,B x.2.2.1))
  let h255 := ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,D x.1.1.2,B x.1.2.1,B x.2.2.1))
  have e1_1 : ent P1 (fun x => (A x.1)) = h1 := (Eq.trans (c1.entL (fun x => (A x))) rfl)
  have e1_2 : ent P2 (fun x => (A x.1.1)) = h1 := (Eq.trans (c2.entL (fun x => (A x.1))) (Eq.trans (c1.entL (fun x => (A x))) rfl))
  have e1_3 : ent P3 (fun x => (A x.1.1.1)) = h1 := (Eq.trans (c3.entL (fun x => (A x.1.1))) (Eq.trans (c2.entL (fun x => (A x.1))) (Eq.trans (c1.entL (fun x => (A x))) rfl)))
  have e2_1 : ent P1 (fun x => (B x.1)) = h2 := (Eq.trans (c1.entL (fun x => (B x))) rfl)
  have e2_2 : ent P2 (fun x => (B x.1.1)) = h2 := (Eq.trans (c2.entL (fun x => (B x.1))) (Eq.trans (c1.entL (fun x => (B x))) rfl))
  have e2_3 : ent P3 (fun x => (B x.1.1.1)) = h2 := (Eq.trans (c3.entL (fun x => (B x.1.1))) (Eq.trans (c2.entL (fun x => (B x.1))) (Eq.trans (c1.entL (fun x => (B x))) rfl)))
  have e3_1 : ent P1 (fun x => (A x.1,B x.1)) = h3 := (Eq.trans (c1.entL (fun x => (A x,B x))) rfl)
  have e4_1 : ent P1 (fun x => (C x.1)) = h4 := (Eq.trans (c1.entL (fun x => (C x))) rfl)
  have e5_1 : ent P1 (fun x => (A x.1,C x.1)) = h5 := (Eq.trans (c1.entL (fun x => (A x,C x))) rfl)
  have e5_2 : ent P2 (fun x => (A x.1.1,C x.1.1)) = h5 := (Eq.trans (c2.entL (fun x => (A x.1,C x.1))) (Eq.trans (c1.entL (fun x => (A x,C x))) rfl))
  have e6_1 : ent P1 (fun x => (B x.1,C x.1)) = h6 := (Eq.trans (c1.entL (fun x => (B x,C x))) rfl)
  have e7_1 : ent P1 (fun x => (A x.1,B x.1,C x.1)) = h7 := (Eq.trans (c1.entL (fun x => (A x,B x,C x))) rfl)
  have e7_2 : ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1)) = h7 := (Eq.trans (c2.entL (fun x => (A x.1,B x.1,C x.1))) (Eq.trans (c1.entL (fun x => (A x,B x,C x))) rfl))
  have e9_2 : ent P2 (fun x => (A x.1.1,D x.1.1)) = h9 := (Eq.trans (c2.entL (fun x => (A x.1,D x.1))) (Eq.trans (c1.entL (fun x => (A x,D x))) rfl))
  have e9_3 : ent P3 (fun x => (A x.1.1.1,D x.1.1.1)) = h9 := (Eq.trans (c3.entL (fun x => (A x.1.1,D x.1.1))) (Eq.trans (c2.entL (fun x => (A x.1,D x.1))) (Eq.trans (c1.entL (fun x => (A x,D x))) rfl)))
  have e10_2 : ent P2 (fun x => (B x.1.1,D x.1.1)) = h10 := (Eq.trans (c2.entL (fun x => (B x.1,D x.1))) (Eq.trans (c1.entL (fun x => (B x,D x))) rfl))
  have e10_3 : ent P3 (fun x => (B x.1.1.1,D x.1.1.1)) = h10 := (Eq.trans (c3.entL (fun x => (B x.1.1,D x.1.1))) (Eq.trans (c2.entL (fun x => (B x.1,D x.1))) (Eq.trans (c1.entL (fun x => (B x,D x))) rfl)))
  have e11_2 : ent P2 (fun x => (A x.1.1,B x.1.1,D x.1.1)) = h11 := (Eq.trans (c2.entL (fun x => (A x.1,B x.1,D x.1))) (Eq.trans (c1.entL (fun x => (A x,B x,D x))) rfl))
  have e11_3 : ent P3 (fun x => (A x.1.1.1,B x.1.1.1,D x.1.1.1)) = h11 := (Eq.trans (c3.entL (fun x => (A x.1.1,B x.1.1,D x.1.1))) (Eq.trans (c2.entL (fun x => (A x.1,B x.1,D x.1))) (Eq.trans (c1.entL (fun x => (A x,B x,D x))) rfl)))
  have e12_1 : ent P1 (fun x => (C x.1,D x.1)) = h12 := (Eq.trans (c1.entL (fun x => (C x,D x))) rfl)
  have e12_3 : ent P3 (fun x => (C x.1.1.1,D x.1.1.1)) = h12 := (Eq.trans (c3.entL (fun x => (C x.1.1,D x.1.1))) (Eq.trans (c2.entL (fun x => (C x.1,D x.1))) (Eq.trans (c1.entL (fun x => (C x,D x))) rfl)))
  have e14_1 : ent P1 (fun x => (B x.1,C x.1,D x.1)) = h14 := (Eq.trans (c1.entL (fun x => (B x,C x,D x))) rfl)
  have e14_3 : ent P3 (fun x => (B x.1.1.1,C x.1.1.1,D x.1.1.1)) = h14 := (Eq.trans (c3.entL (fun x => (B x.1.1,C x.1.1,D x.1.1))) (Eq.trans (c2.entL (fun x => (B x.1,C x.1,D x.1))) (Eq.trans (c1.entL (fun x => (B x,C x,D x))) rfl)))
  have e15_1 : ent P1 (fun x => (A x.1,B x.1,C x.1,D x.1)) = h15 := (Eq.trans (c1.entL (fun x => (A x,B x,C x,D x))) rfl)
  have e15_2 : ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1,D x.1.1)) = h15 := (Eq.trans (c2.entL (fun x => (A x.1,B x.1,C x.1,D x.1))) (Eq.trans (c1.entL (fun x => (A x,B x,C x,D x))) rfl))
  have e15_3 : ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,D x.1.1.1)) = h15 := (Eq.trans (c3.entL (fun x => (A x.1.1,B x.1.1,C x.1.1,D x.1.1))) (Eq.trans (c2.entL (fun x => (A x.1,B x.1,C x.1,D x.1))) (Eq.trans (c1.entL (fun x => (A x,B x,C x,D x))) rfl)))
  have e16_2 : ent P2 (fun x => (A x.1.2)) = h16 := (Eq.trans (c2.entL (fun x => (A x.2))) rfl)
  have e16_3 : ent P3 (fun x => (A x.1.1.2)) = h16 := (Eq.trans (c3.entL (fun x => (A x.1.2))) (Eq.trans (c2.entL (fun x => (A x.2))) rfl))
  have e17_3 : ent P3 (fun x => (A x.1.1.1,A x.1.1.2)) = h17 := (Eq.trans (c3.entL (fun x => (A x.1.1,A x.1.2))) (Eq.trans (c2.entL (fun x => (A x.1,A x.2))) rfl))
  have e20_2 : ent P2 (fun x => (C x.1.1,A x.1.2)) = h20 := (Eq.trans (c2.entL (fun x => (C x.1,A x.2))) rfl)
  have e21_2 : ent P2 (fun x => (A x.1.1,C x.1.1,A x.1.2)) = h21 := (Eq.trans (c2.entL (fun x => (A x.1,C x.1,A x.2))) rfl)
  have e21_3 : ent P3 (fun x => (A x.1.1.1,C x.1.1.1,A x.1.1.2)) = h21 := (Eq.trans (c3.entL (fun x => (A x.1.1,C x.1.1,A x.1.2))) (Eq.trans (c2.entL (fun x => (A x.1,C x.1,A x.2))) rfl))
  have e22_2 : ent P2 (fun x => (B x.1.1,C x.1.1,A x.1.2)) = h22 := (Eq.trans (c2.entL (fun x => (B x.1,C x.1,A x.2))) rfl)
  have e23_2 : ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1,A x.1.2)) = h23 := (Eq.trans (c2.entL (fun x => (A x.1,B x.1,C x.1,A x.2))) rfl)
  have e23_3 : ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,A x.1.1.2)) = h23 := (Eq.trans (c3.entL (fun x => (A x.1.1,B x.1.1,C x.1.1,A x.1.2))) (Eq.trans (c2.entL (fun x => (A x.1,B x.1,C x.1,A x.2))) rfl))
  have e28_2 : ent P2 (fun x => (C x.1.1,D x.1.1,A x.1.2)) = h28 := (Eq.trans (c2.entL (fun x => (C x.1,D x.1,A x.2))) rfl)
  have e31_2 : ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1,D x.1.1,A x.1.2)) = h31 := (Eq.trans (c2.entL (fun x => (A x.1,B x.1,C x.1,D x.1,A x.2))) rfl)
  have e34_2 : ent P2 (fun x => (B x.1.1,D x.1.2)) = h34 := (Eq.trans (c2.entL (fun x => (B x.1,D x.2))) rfl)
  have e34_3 : ent P3 (fun x => (B x.1.1.1,D x.1.1.2)) = h34 := (Eq.trans (c3.entL (fun x => (B x.1.1,D x.1.2))) (Eq.trans (c2.entL (fun x => (B x.1,D x.2))) rfl))
  have e36_2 : ent P2 (fun x => (C x.1.1,D x.1.2)) = h36 := (Eq.trans (c2.entL (fun x => (C x.1,D x.2))) rfl)
  have e36_3 : ent P3 (fun x => (C x.1.1.1,D x.1.1.2)) = h36 := (Eq.trans (c3.entL (fun x => (C x.1.1,D x.1.2))) (Eq.trans (c2.entL (fun x => (C x.1,D x.2))) rfl))
  have e38_2 : ent P2 (fun x => (B x.1.1,C x.1.1,D x.1.2)) = h38 := (Eq.trans (c2.entL (fun x => (B x.1,C x.1,D x.2))) rfl)
  have e48_2 : ent P2 (fun x => (A x.1.2,D x.1.2)) = h48 := (Eq.trans (c2.entL (fun x => (A x.2,D x.2))) rfl)
  have e48_3 : ent P3 (fun x => (A x.1.1.2,D x.1.1.2)) = h48 := (Eq.trans (c3.entL (fun x => (A x.1.2,D x.1.2))) (Eq.trans (c2.entL (fun x => (A x.2,D x.2))) rfl))
  have e50_2 : ent P2 (fun x => (B x.1.1,A x.1.2,D x.1.2)) = h50 := (Eq.trans (c2.entL (fun x => (B x.1,A x.2,D x.2))) rfl)
  have e50_3 : ent P3 (fun x => (B x.1.1.1,A x.1.1.2,D x.1.1.2)) = h50 := (Eq.trans (c3.entL (fun x => (B x.1.1,A x.1.2,D x.1.2))) (Eq.trans (c2.entL (fun x => (B x.1,A x.2,D x.2))) rfl))
  have e52_3 : ent P3 (fun x => (C x.1.1.1,A x.1.1.2,D x.1.1.2)) = h52 := (Eq.trans (c3.entL (fun x => (C x.1.1,A x.1.2,D x.1.2))) (Eq.trans (c2.entL (fun x => (C x.1,A x.2,D x.2))) rfl))
  have e54_2 : ent P2 (fun x => (B x.1.1,C x.1.1,A x.1.2,D x.1.2)) = h54 := (Eq.trans (c2.entL (fun x => (B x.1,C x.1,A x.2,D x.2))) rfl)
  have e54_3 : ent P3 (fun x => (B x.1.1.1,C x.1.1.1,A x.1.1.2,D x.1.1.2)) = h54 := (Eq.trans (c3.entL (fun x => (B x.1.1,C x.1.1,A x.1.2,D x.1.2))) (Eq.trans (c2.entL (fun x => (B x.1,C x.1,A x.2,D x.2))) rfl))
  have e62_3 : ent P3 (fun x => (B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,D x.1.1.2)) = h62 := (Eq.trans (c3.entL (fun x => (B x.1.1,C x.1.1,D x.1.1,A x.1.2,D x.1.2))) (Eq.trans (c2.entL (fun x => (B x.1,C x.1,D x.1,A x.2,D x.2))) rfl))
  have e63_3 : ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,D x.1.1.2)) = h63 := (Eq.trans (c3.entL (fun x => (A x.1.1,B x.1.1,C x.1.1,D x.1.1,A x.1.2,D x.1.2))) (Eq.trans (c2.entL (fun x => (A x.1,B x.1,C x.1,D x.1,A x.2,D x.2))) rfl))
  have e87_3 : ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,A x.1.1.2,B x.1.2.1)) = h87 := (Eq.trans (c3.entL (fun x => (A x.1.1,B x.1.1,C x.1.1,A x.1.2,B x.2.1))) rfl)
  have e119_3 : ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,A x.1.1.2,D x.1.1.2,B x.1.2.1)) = h119 := (Eq.trans (c3.entL (fun x => (A x.1.1,B x.1.1,C x.1.1,A x.1.2,D x.1.2,B x.2.1))) rfl)
  have e126_3 : ent P3 (fun x => (B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,D x.1.1.2,B x.1.2.1)) = h126 := (Eq.trans (c3.entL (fun x => (B x.1.1,C x.1.1,D x.1.1,A x.1.2,D x.1.2,B x.2.1))) rfl)
  have e127_3 : ent P3 (fun x => (A x.1.1.1,B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,D x.1.1.2,B x.1.2.1)) = h127 := (Eq.trans (c3.entL (fun x => (A x.1.1,B x.1.1,C x.1.1,D x.1.1,A x.1.2,D x.1.2,B x.2.1))) rfl)
  have r0 : h54 + h15 - h6 - h63 = 0 := by
    have H := c1.ci (f := (fun x => (A x,B x,C x,D x))) (g := (fun x => (A x,B x,C x,D x))) (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only) (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h54 = ent P0 (fun x => (A x,B x,C x,D x)) := by
      refine Eq.trans ?_ (c1.entR (fun x => (A x,B x,C x,D x)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h63 = ent P1 (fun x => ((A x.1,B x.1,C x.1,D x.1),(A x.2,B x.2,C x.2,D x.2))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    rw [hg,hj,add_comm]; exact H
  have r3 : h50 - h11 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x,B x,D x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r4 : h48 - h9 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x,D x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r6 : h36 - h12 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (C x,D x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r7 : h34 - h10 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (B x,D x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r9 : h22 - h7 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x,B x,C x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r10 : h20 - h5 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x,C x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r11 : h18 - h3 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x,B x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r12 : h16 - h1 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r13 : h85 + h63 - h21 - h127 = 0 := by
    have H := c2.ci (f := (fun x => (A x.1,B x.1,C x.1,D x.1,A x.2,D x.2))) (g := (fun x => (A x.1,B x.1,C x.1,A x.2))) (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only) (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h85 = ent P1 (fun x => (A x.1,B x.1,C x.1,A x.2)) := by
      refine Eq.trans ?_ (c2.entR (fun x => (A x.1,B x.1,C x.1,A x.2)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h127 = ent P2 (fun x => ((A x.1.1,B x.1.1,C x.1.1,D x.1.1,A x.1.2,D x.1.2),(A x.2.1,B x.2.1,C x.2.1,A x.2.2))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    rw [hg,hj,add_comm]; exact H
  have r14 : h85 - h23 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1,B x.1,C x.1,A x.2))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r15 : h84 - h22 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1,C x.1,A x.2))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r16 : h81 - h19 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1,B x.1,A x.2))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r17 : h80 - h18 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1,A x.2))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r18 : h69 - h7 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1,B x.1,C x.1))) e7_1)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r19 : h68 - h6 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1,C x.1))) e6_1)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r20 : h65 - h3 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1,B x.1))) e3_1)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r21 : h64 - h2 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1))) e2_1)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r22 : h147 + h127 - h19 - h255 = 0 := by
    have H := c3.ci (f := (fun x => (A x.1.1,B x.1.1,C x.1.1,D x.1.1,A x.1.2,D x.1.2,B x.2.1))) (g := (fun x => (A x.1.1,B x.1.1,A x.1.2,B x.2.1))) (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only) (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h147 = ent P2 (fun x => (A x.1.1,B x.1.1,A x.1.2,B x.2.1)) := by
      refine Eq.trans ?_ (c3.entR (fun x => (A x.1.1,B x.1.1,A x.1.2,B x.2.1)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h255 = ent P3 (fun x => ((A x.1.1.1,B x.1.1.1,C x.1.1.1,D x.1.1.1,A x.1.1.2,D x.1.1.2,B x.1.2.1),(A x.2.1.1,B x.2.1.1,A x.2.1.2,B x.2.2.1))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hz : ent P2 (fun x => (A x.1.1,B x.1.1,A x.1.2)) = h19 := c2.entL (fun x => (A x.1,B x.1,A x.2))
    rw [hz] at H
    rw [hg,hj,add_comm]; exact H
  have r23 : h147 - h83 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.1,B x.1.1,A x.1.2,B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r25 : h145 - h81 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.1,A x.1.2,B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r26 : h144 - h80 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.2,B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r28 : h130 - h66 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (B x.1.1,B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r29 : h129 - h65 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.1,B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r30 : h128 - h64 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r57 : 0 ≤ h181 + h182 - h180 - h183 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r65 : 0 ≤ h149 + h150 - h148 - h151 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r68 : 0 ≤ h137 + h138 - h136 - h139 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r93 : 0 ≤ h37 + h38 - h36 - h39 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r153 : 0 ≤ h51 + h54 - h50 - h55 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r252 : 0 ≤ h165 + h180 - h164 - h181 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r262 : 0 ≤ h129 + h144 - h128 - h145 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r279 : 0 ≤ h47 + h62 - h46 - h63 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r283 : 0 ≤ h39 + h54 - h38 - h55 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r292 : 0 ≤ h5 + h20 - h4 - h21 := by
    rw [← e5_1, ← e4_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r324 : 0 ≤ h133 + h164 - h132 - h165 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r331 : 0 ≤ h87 + h118 - h86 - h119 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r347 : 0 ≤ h23 + h54 - h22 - h55 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r350 : 0 ≤ h17 + h48 - h16 - h49 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r351 : 0 ≤ h15 + h46 - h14 - h47 := by
    rw [← e15_1, ← e14_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r357 : 0 ≤ h3 + h34 - h2 - h35 := by
    rw [← e3_1, ← e2_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r423 : 0 ≤ h127 + h254 - h126 - h255 := by
    rw [← e127_3, ← e126_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r638 : 0 ≤ h162 + h176 - h160 - h178 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r639 : 0 ≤ h143 + h157 - h141 - h159 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r644 : 0 ≤ h134 + h148 - h132 - h150 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r654 : 0 ≤ h98 + h112 - h96 - h114 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r669 : 0 ≤ h35 + h49 - h33 - h51 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r672 : 0 ≤ h14 + h28 - h12 - h30 := by
    rw [← e14_1, ← e12_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r788 : 0 ≤ h38 + h100 - h36 - h102 := by
    rw [← e38_2, ← e36_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r796 : 0 ≤ h22 + h84 - h20 - h86 := by
    rw [← e22_2, ← e20_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r803 : 0 ≤ h7 + h69 - h5 - h71 := by
    rw [← e7_2, ← e5_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r844 : 0 ≤ h54 + h180 - h52 - h182 := by
    rw [← e54_3, ← e52_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r864 : 0 ≤ h14 + h140 - h12 - h142 := by
    rw [← e14_3, ← e12_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r902 : 0 ≤ h132 + h136 - h128 - h140 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r979 : 0 ≤ h71 + h83 - h67 - h87 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1030 : 0 ≤ h132 + h160 - h128 - h164 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1046 : 0 ≤ h68 + h96 - h64 - h100 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1061 : 0 ≤ h5 + h33 - h1 - h37 := by
    rw [← e5_1, ← e1_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1100 : 0 ≤ h54 + h114 - h50 - h118 := by
    rw [← e54_2, ← e50_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1119 : 0 ≤ h15 + h75 - h11 - h79 := by
    rw [← e15_2, ← e11_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1164 : 0 ≤ h54 + h178 - h50 - h182 := by
    rw [← e54_3, ← e50_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1181 : 0 ≤ h21 + h145 - h17 - h149 := by
    rw [← e21_3, ← e17_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1183 : 0 ≤ h15 + h139 - h11 - h143 := by
    rw [← e15_3, ← e11_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1216 : 0 ≤ h142 + h150 - h134 - h158 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1217 : 0 ≤ h141 + h149 - h133 - h157 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1231 : 0 ≤ h79 + h87 - h71 - h95 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1239 : 0 ≤ h47 + h55 - h39 - h63 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1247 : 0 ≤ h15 + h23 - h7 - h31 := by
    rw [← e15_1, ← e7_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1271 : 0 ≤ h159 + h183 - h151 - h191 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1272 : 0 ≤ h158 + h182 - h150 - h190 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1287 : 0 ≤ h95 + h119 - h87 - h127 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1304 : 0 ≤ h30 + h54 - h22 - h62 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1311 : 0 ≤ h15 + h39 - h7 - h47 := by
    rw [← e15_1, ← e7_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1367 : 0 ≤ h31 + h87 - h23 - h95 := by
    rw [← e31_2, ← e23_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1380 : 0 ≤ h10 + h66 - h2 - h74 := by
    rw [← e10_2, ← e2_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1383 : 0 ≤ h127 + h247 - h119 - h255 := by
    rw [← e127_3, ← e119_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1444 : 0 ≤ h10 + h130 - h2 - h138 := by
    rw [← e10_3, ← e2_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1445 : 0 ≤ h9 + h129 - h1 - h137 := by
    rw [← e9_3, ← e1_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1552 : 0 ≤ h54 + h102 - h38 - h118 := by
    rw [← e54_2, ← e38_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1618 : 0 ≤ h52 + h164 - h36 - h180 := by
    rw [← e52_3, ← e36_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1680 : 0 ≤ h54 + h86 - h22 - h118 := by
    rw [← e54_2, ← e22_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1686 : 0 ≤ h48 + h80 - h16 - h112 := by
    rw [← e48_2, ← e16_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1700 : 0 ≤ h34 + h66 - h2 - h98 := by
    rw [← e34_2, ← e2_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1711 : 0 ≤ h119 + h215 - h87 - h247 := by
    rw [← e119_3, ← e87_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1750 : 0 ≤ h48 + h144 - h16 - h176 := by
    rw [← e48_3, ← e16_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1764 : 0 ≤ h34 + h130 - h2 - h162 := by
    rw [← e34_3, ← e2_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1767 : 0 ≤ h127 + h191 - h63 - h255 := by
    rw [← e127_3, ← e63_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1768 : 0 ≤ h126 + h190 - h62 - h254 := by
    rw [← e126_3, ← e62_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1807 : 0 ≤ h87 + h151 - h23 - h215 := by
    rw [← e87_3, ← e23_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have z4 : 0 ≤ poly 4 h1 h2 h4 h3 h5 h6 h7 h9 h10 h11 h12 := ek_nonneg 4 (by decide) P0 A B C D
  have z22 : 0 ≤ poly 22 h1 h66 h20 h67 h21 h86 h87 h9 h74 h75 h28 := by
    have cut := ek_nonneg 22 (by decide) P2 (fun x => (A x.1.1)) (fun x => (B x.1.1,B x.2.1)) (fun x => (C x.1.1,A x.1.2)) (fun x => (D x.1.1))
    unfold E at cut
    have f0 : ent P2 (fun x => (A x.1.1)) = h1 := e1_2
    have f1 : ent P2 (fun x => (B x.1.1,B x.2.1)) = h66 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (B x.1.1,B x.2.1)) = h66 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
    have f2 : ent P2 (fun x => (C x.1.1,A x.1.2)) = h20 := by
      refine Eq.trans ?_ e20_2
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
    have f3 : ent P2 (fun x => ((A x.1.1),(B x.1.1,B x.2.1))) = h67 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (A x.1.1,B x.1.1,B x.2.1)) = h67 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
    have f4 : ent P2 (fun x => ((A x.1.1),(C x.1.1,A x.1.2))) = h21 := by
      refine Eq.trans ?_ e21_2
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
    have f5 : ent P2 (fun x => ((B x.1.1,B x.2.1),(C x.1.1,A x.1.2))) = h86 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (B x.1.1,C x.1.1,A x.1.2,B x.2.1)) = h86 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
    have f6 : ent P2 (fun x => ((A x.1.1),(B x.1.1,B x.2.1),(C x.1.1,A x.1.2))) = h87 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (A x.1.1,B x.1.1,C x.1.1,A x.1.2,B x.2.1)) = h87 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
    have f7 : ent P2 (fun x => ((A x.1.1),(D x.1.1))) = h9 := by
      refine Eq.trans ?_ e9_2
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
    have f8 : ent P2 (fun x => ((B x.1.1,B x.2.1),(D x.1.1))) = h74 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (B x.1.1,D x.1.1,B x.2.1)) = h74 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
    have f9 : ent P2 (fun x => ((A x.1.1),(B x.1.1,B x.2.1),(D x.1.1))) = h75 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (A x.1.1,B x.1.1,D x.1.1,B x.2.1)) = h75 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
    have f10 : ent P2 (fun x => ((C x.1.1,A x.1.2),(D x.1.1))) = h28 := by
      refine Eq.trans ?_ e28_2
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
    rw [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] at cut
    exact cut
  have result := account h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h28 h30 h31 h33 h34 h35 h36 h37 h38 h39 h46 h47 h48 h49 h50 h51 h52 h54 h55 h62 h63 h64 h65 h66 h67 h68 h69 h71 h74 h75 h79 h80 h81 h83 h84 h85 h86 h87 h95 h96 h98 h100 h102 h112 h114 h118 h119 h126 h127 h128 h129 h130 h132 h133 h134 h136 h137 h138 h139 h140 h141 h142 h143 h144 h145 h147 h148 h149 h150 h151 h157 h158 h159 h160 h162 h164 h165 h176 h178 h180 h181 h182 h183 h190 h191 h215 h247 h254 h255
    r0 r3 r4 r6 r7 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r25 r26 r28 r29 r30 r57 r65 r68 r93 r153 r252 r262 r279 r283 r292 r324 r331 r347 r350 r351 r357 r423 r638 r639 r644 r654 r669 r672 r788 r796 r803 r844 r864 r902 r979 r1030 r1046 r1061 r1100 r1119 r1164 r1181 r1183 r1216 r1217 r1231 r1239 r1247 r1271 r1272 r1287 r1304 r1311 r1367 r1380 r1383 r1444 r1445 r1552 r1618 r1680 r1686 r1700 r1711 r1750 r1764 r1767 r1768 r1807 z4 z22
  exact nonneg_of_mul_nonneg_right result (by norm_num : (0:ℝ) < 570)

private theorem stepSum (x : ℝ) (hx : 4 ≤ x) (h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h31 : ℝ)
    (r0 : h22 + h15 - h6 - h31 = 0)
    (r1 : h22 - h7 = 0)
    (r2 : h20 - h5 = 0)
    (r3 : h18 - h3 = 0)
    (r4 : h16 - h1 = 0)
    (r11 : 0 ≤ h25 + h26 - h24 - h27)
    (r35 : 0 ≤ h13 + h28 - h12 - h29)
    (r39 : 0 ≤ h5 + h20 - h4 - h21)
    (r40 : 0 ≤ h3 + h18 - h2 - h19)
    (r58 : 0 ≤ h15 + h29 - h13 - h31)
    (r69 : 0 ≤ h20 + h24 - h16 - h28)
    (r74 : 0 ≤ h15 + h27 - h11 - h31)
    (r82 : 0 ≤ h15 + h23 - h7 - h31)
    (r87 : 0 ≤ h10 + h18 - h2 - h26)
    (r88 : 0 ≤ h9 + h17 - h1 - h25)
    : 0 ≤ tilt x h1 h2 h4 h3 h5 h6 h7 h9 h10 h11 h12 - tilt (x-1) h17 h18 h20 h19 h21 h22 h23 h25 h26 h27 h28 := by
  unfold tilt poly
  have h1 : 0 ≤ x := by linarith
  have h2 : 0 ≤ x*(x+1)/2-1-8/95 := by nlinarith
  have h4 : 0 ≤ x*(x+1)/2-1+1076/285 := by nlinarith
  have h3 : 0 ≤ x*x-2+1076/285-8/95 := by nlinarith
  linear_combination
    (x*x+2*x-2+1076/285-8/95) * r0 - (2*x+1) * r1 + (x+1) * r2 + (x+1) * r3 - 1 * r4
     + 1 * r11 + x * r35 + (x*(x+1)/2-1+1076/285) * r39 + (x*(x+1)/2-1-8/95) * r40 + x * r58
     + 1 * r69 + x * r74 + (x*x-2+1076/285-8/95) * r82 + x * r87 + x * r88

theorem lift_step (k : ℕ) (hk : 4 ≤ k) (P0 : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    ∃ P1 : FinProb (Ω × Ω), Copy P0 (fun x => (B x,C x)) P1 ∧
      T (k-1) P1 (fun x => (A x.1,A x.2)) (fun x => (B x.1,A x.2))
        (fun x => (C x.1,A x.2)) (fun x => D x.1) ≤ T k P0 A B C D := by
  obtain ⟨P1,c1⟩ := exists_cond_copy P0 (fun x => (B x,C x))
  refine ⟨P1,c1,?_⟩
  let h1 := ent P0 (fun x => (A x))
  let h2 := ent P0 (fun x => (B x))
  let h3 := ent P0 (fun x => (A x,B x))
  let h4 := ent P0 (fun x => (C x))
  let h5 := ent P0 (fun x => (A x,C x))
  let h6 := ent P0 (fun x => (B x,C x))
  let h7 := ent P0 (fun x => (A x,B x,C x))
  let h9 := ent P0 (fun x => (A x,D x))
  let h10 := ent P0 (fun x => (B x,D x))
  let h11 := ent P0 (fun x => (A x,B x,D x))
  let h12 := ent P0 (fun x => (C x,D x))
  let h13 := ent P0 (fun x => (A x,C x,D x))
  let h15 := ent P0 (fun x => (A x,B x,C x,D x))
  let h16 := ent P1 (fun x => (A x.2))
  let h17 := ent P1 (fun x => (A x.1,A x.2))
  let h18 := ent P1 (fun x => (B x.1,A x.2))
  let h19 := ent P1 (fun x => (A x.1,B x.1,A x.2))
  let h20 := ent P1 (fun x => (C x.1,A x.2))
  let h21 := ent P1 (fun x => (A x.1,C x.1,A x.2))
  let h22 := ent P1 (fun x => (B x.1,C x.1,A x.2))
  let h23 := ent P1 (fun x => (A x.1,B x.1,C x.1,A x.2))
  let h24 := ent P1 (fun x => (D x.1,A x.2))
  let h25 := ent P1 (fun x => (A x.1,D x.1,A x.2))
  let h26 := ent P1 (fun x => (B x.1,D x.1,A x.2))
  let h27 := ent P1 (fun x => (A x.1,B x.1,D x.1,A x.2))
  let h28 := ent P1 (fun x => (C x.1,D x.1,A x.2))
  let h29 := ent P1 (fun x => (A x.1,C x.1,D x.1,A x.2))
  let h31 := ent P1 (fun x => (A x.1,B x.1,C x.1,D x.1,A x.2))
  have e1_1 : ent P1 (fun x => (A x.1)) = h1 := Eq.trans (c1.entL (fun x => (A x))) (rfl)
  have e2_1 : ent P1 (fun x => (B x.1)) = h2 := Eq.trans (c1.entL (fun x => (B x))) (rfl)
  have e3_1 : ent P1 (fun x => (A x.1,B x.1)) = h3 := Eq.trans (c1.entL (fun x => (A x,B x))) (rfl)
  have e4_1 : ent P1 (fun x => (C x.1)) = h4 := Eq.trans (c1.entL (fun x => (C x))) (rfl)
  have e5_1 : ent P1 (fun x => (A x.1,C x.1)) = h5 := Eq.trans (c1.entL (fun x => (A x,C x))) (rfl)
  have e7_1 : ent P1 (fun x => (A x.1,B x.1,C x.1)) = h7 := Eq.trans (c1.entL (fun x => (A x,B x,C x))) (rfl)
  have e9_1 : ent P1 (fun x => (A x.1,D x.1)) = h9 := Eq.trans (c1.entL (fun x => (A x,D x))) (rfl)
  have e10_1 : ent P1 (fun x => (B x.1,D x.1)) = h10 := Eq.trans (c1.entL (fun x => (B x,D x))) (rfl)
  have e11_1 : ent P1 (fun x => (A x.1,B x.1,D x.1)) = h11 := Eq.trans (c1.entL (fun x => (A x,B x,D x))) (rfl)
  have e12_1 : ent P1 (fun x => (C x.1,D x.1)) = h12 := Eq.trans (c1.entL (fun x => (C x,D x))) (rfl)
  have e13_1 : ent P1 (fun x => (A x.1,C x.1,D x.1)) = h13 := Eq.trans (c1.entL (fun x => (A x,C x,D x))) (rfl)
  have e15_1 : ent P1 (fun x => (A x.1,B x.1,C x.1,D x.1)) = h15 := Eq.trans (c1.entL (fun x => (A x,B x,C x,D x))) (rfl)
  have r0 : h22 + h15 - h6 - h31 = 0 := by
    have H := c1.ci (f := (fun x => (A x,B x,C x,D x))) (g := (fun x => (A x,B x,C x))) (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only) (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h22 = ent P0 (fun x => (A x,B x,C x)) := by
      refine Eq.trans ?_ (c1.entR (fun x => (A x,B x,C x)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h31 = ent P1 (fun x => ((A x.1,B x.1,C x.1,D x.1),(A x.2,B x.2,C x.2))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    rw [hg,hj,add_comm]; exact H
  have r1 : h22 - h7 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x,B x,C x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r2 : h20 - h5 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x,C x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r3 : h18 - h3 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x,B x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r4 : h16 - h1 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r11 : 0 ≤ h25 + h26 - h24 - h27 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r35 : 0 ≤ h13 + h28 - h12 - h29 := by
    rw [← e13_1, ← e12_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r39 : 0 ≤ h5 + h20 - h4 - h21 := by
    rw [← e5_1, ← e4_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r40 : 0 ≤ h3 + h18 - h2 - h19 := by
    rw [← e3_1, ← e2_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r58 : 0 ≤ h15 + h29 - h13 - h31 := by
    rw [← e15_1, ← e13_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r69 : 0 ≤ h20 + h24 - h16 - h28 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r74 : 0 ≤ h15 + h27 - h11 - h31 := by
    rw [← e15_1, ← e11_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r82 : 0 ≤ h15 + h23 - h7 - h31 := by
    rw [← e15_1, ← e7_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r87 : 0 ≤ h10 + h18 - h2 - h26 := by
    rw [← e10_1, ← e2_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r88 : 0 ≤ h9 + h17 - h1 - h25 := by
    rw [← e9_1, ← e1_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have result := stepSum k (by exact_mod_cast hk) h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h31
    r0 r1 r2 r3 r4 r11 r35 r39 r40 r58 r69 r74 r82 r87 r88
  have f1 : ent P1 (fun x => ((A x.1,A x.2))) = h17 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
  have f2 : ent P1 (fun x => ((B x.1,A x.2))) = h18 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
  have f4 : ent P1 (fun x => ((C x.1,A x.2))) = h20 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
  have f3 : ent P1 (fun x => ((A x.1,A x.2),(B x.1,A x.2))) = h19 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f5 : ent P1 (fun x => ((A x.1,A x.2),(C x.1,A x.2))) = h21 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f6 : ent P1 (fun x => ((B x.1,A x.2),(C x.1,A x.2))) = h22 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f7 : ent P1 (fun x => ((A x.1,A x.2),(B x.1,A x.2),(C x.1,A x.2))) = h23 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f9 : ent P1 (fun x => ((A x.1,A x.2),D x.1)) = h25 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f10 : ent P1 (fun x => ((B x.1,A x.2),D x.1)) = h26 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f11 : ent P1 (fun x => ((A x.1,A x.2),(B x.1,A x.2),D x.1)) = h27 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f12 : ent P1 (fun x => ((C x.1,A x.2),D x.1)) = h28 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  unfold T
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, f1, f2, f4, f3, f5, f6, f7, f9, f10, f11, f12]
  exact sub_nonneg.mp result

theorem valid (k : ℕ) (hk : 3 ≤ k) (P : FinProb Ω) (A : Ω → α) (B : Ω → β)
    (C : Ω → γ) (D : Ω → δ) : 0 ≤ T k P A B C D := by
  induction k, hk using Nat.le_induction generalizing Ω α β γ P A B C D with
  | base => exact base P A B C D
  | succ k hk ih =>
    obtain ⟨Q,_,h⟩ := lift_step (k+1) (by omega) P A B C D
    exact (ih Q _ _ _ _).trans h

theorem forty (P : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    0 ≤ T 40 P A B C D := valid 40 (by decide) P A B C D
end C3b.Tilt
