import Erdos617.Coefficients

/-! The range from 160 through 999. -/

namespace Bounty

/- VII. The estimates for r from 160 to 999 -/

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Lamp

def single (rateY bandB ratioQ flagL rateM rateS rateX shiftX flagH rateR ratioP flagB flagI rateU : ℕ) (B : Block 6) : Bool :=
  let b := 284
  let a0 := Pack.const 1
  let a1 := Pack.aff b 32 (B 1).1 (B 1).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 32 1 1)
  let a4 := a3.plus a1
  let a5 := Pack.const 2
  let a6 := Pack.const rateY
  let a7 := Pack.const 1
  let a8 := a6.times a7
  let a9 := a5.times a8
  let a10 := a2.plus a9
  let a11 := Pack.const bandB
  let a12 := a11.times a7
  let a13 := a10.times a12
  let a14 := Pack.aff b 8 (B 2).1 (B 2).2
  let a15 := a13.times a14
  let a16 := Pack.const ratioQ
  let a17 := a16.times a7
  let a18 := Pack.aff b 160 (B 0).1 (B 0).2
  let a19 := a18.times a1
  let a20 := a17.times a19
  let a21 := a12.times (Pack.aff b 8 1 1)
  let a22 := a21.minus a14
  let a23 := a20.times a22
  let a24 := a15.times (Pack.const 100000)
  let a25 := a24.times (Pack.aff b 160 1 1)
  let a26 := a25.times (Pack.aff b 32 1 1)
  let a27 := a26.plus a23
  let a28 := Pack.const flagL
  let a29 := a28.times a7
  let a30 := Pack.const 7
  let a31 := a30.times a1
  let a32 := a31.times a1
  let a33 := Pack.const 5
  let a34 := Pack.aff b 1 (B 5).1 (B 5).2
  let a35 := a33.times a34
  let a36 := a35.times a1
  let a37 := a32.times (Pack.aff b 1 1 1)
  let a38 := a36.times (Pack.const 5)
  let a39 := a38.times (Pack.aff b 32 1 1)
  let a40 := a37.plus a39
  let a41 := Pack.const 9
  let a42 := a41.times a34
  let a43 := a42.times (Pack.const 2000)
  let a44 := a43.times (Pack.aff b 32 1 1)
  let a45 := a44.times (Pack.aff b 32 1 1)
  let a46 := a40.plus a45
  let a47 := a29.times a46
  let a48 := a2.minus a29
  let a49 := Pack.const 97
  let a50 := a48.times a49
  let a51 := Pack.const rateM
  let a52 := a51.times a7
  let a53 := a50.times a52
  let a54 := a53.times (Pack.const 200)
  let a55 := a54.times (Pack.aff b 32 1 1)
  let a56 := a55.times (Pack.aff b 32 1 1)
  let a57 := a56.times (Pack.aff b 1 1 1)
  let a58 := a47.minus a57
  let a59 := a2.times (Pack.aff b 160 1 1)
  let a60 := a18.minus a59
  let a61 := Pack.const rateS
  let a62 := a61.times a7
  let a63 := a4.times (Pack.const 100000)
  let a64 := a63.times (Pack.aff b 160 1 1)
  let a65 := a64.minus a19
  let a66 := a62.times a65
  let a67 := a0.times (Pack.const 1000000000000000)
  let a68 := a67.times (Pack.aff b 160 1 1)
  let a69 := a68.times (Pack.aff b 32 1 1)
  let a70 := a69.minus a66
  let a71 := a60.times a70
  let a72 := a58.times (Pack.const 5000)
  let a73 := a72.times (Pack.aff b 160 1 1)
  let a74 := a73.times (Pack.aff b 160 1 1)
  let a75 := a71.times (Pack.aff b 32 1 1)
  let a76 := a75.times (Pack.aff b 1 1 1)
  let a77 := a74.plus a76
  let a78 := Pack.const 24999
  let a79 := a78.times a18
  let a80 := a0.times (Pack.const 10000000000)
  let a81 := a80.times (Pack.aff b 160 1 1)
  let a82 := a81.minus a79
  let a83 := a9.times a82
  let a84 := a83.times (Pack.const 100000)
  let a85 := a84.times (Pack.aff b 160 1 1)
  let a86 := a85.times (Pack.aff b 32 1 1)
  let a87 := a86.times (Pack.aff b 32 1 1)
  let a88 := a87.times (Pack.aff b 1 1 1)
  let a89 := a77.minus a88
  let a90 := Pack.const rateX
  let a91 := a90.times a7
  let a92 := Pack.const shiftX
  let a93 := a92.times a7
  let a94 := a65.times (Pack.aff b 8 1 1)
  let a95 := a14.times (Pack.const 100000)
  let a96 := a95.times (Pack.aff b 160 1 1)
  let a97 := a96.times (Pack.aff b 32 1 1)
  let a98 := a94.minus a97
  let a99 := a93.times a98
  let a100 := a91.times (Pack.const 10000000000)
  let a101 := a100.times (Pack.aff b 160 1 1)
  let a102 := a101.times (Pack.aff b 32 1 1)
  let a103 := a102.times (Pack.aff b 8 1 1)
  let a104 := a103.plus a99
  let a105 := a62.times a104
  let a106 := Pack.const 109
  let a107 := a106.times a34
  let a108 := a0.times (Pack.const 10000000)
  let a109 := a108.times (Pack.aff b 1 1 1)
  let a110 := a109.plus a107
  let a111 := a110.times a14
  let a112 := a0.times (Pack.const 1000000000000)
  let a113 := a112.times (Pack.aff b 8 1 1)
  let a114 := a113.times (Pack.aff b 1 1 1)
  let a115 := a114.minus a111
  let a116 := Pack.const flagH
  let a117 := a116.times a7
  let a118 := a117.times a60
  let a119 := a118.times a1
  let a120 := a115.times (Pack.const 1000)
  let a121 := a120.times (Pack.aff b 160 1 1)
  let a122 := a121.times (Pack.aff b 32 1 1)
  let a123 := a119.times (Pack.aff b 8 1 1)
  let a124 := a123.times (Pack.aff b 1 1 1)
  let a125 := a122.minus a124
  let a126 := a5.times a125
  let a127 := Pack.const rateR
  let a128 := a127.times a7
  let a129 := a128.times a104
  let a130 := a126.times (Pack.const 100000)
  let a131 := a129.times (Pack.aff b 1 1 1)
  let a132 := a130.minus a131
  let a133 := a105.times a132
  let a134 := a8.times (Pack.const 1000000000000000)
  let a135 := a134.times (Pack.aff b 160 1 1)
  let a136 := a135.times (Pack.aff b 32 1 1)
  let a137 := a136.times (Pack.aff b 8 1 1)
  let a138 := a105.minus a137
  let a139 := a52.times a1
  let a140 := a139.times (Pack.const 10000000000)
  let a141 := a140.times (Pack.aff b 160 1 1)
  let a142 := a141.times (Pack.aff b 8 1 1)
  let a143 := a138.minus a142
  let a144 := Pack.aff b 2 (B 4).1 (B 4).2
  let a145 := a143.times a144
  let a146 := a133.times (Pack.aff b 2 1 1)
  let a147 := a145.times (Pack.const 1000000000000000)
  let a148 := a147.times (Pack.aff b 160 1 1)
  let a149 := a148.times (Pack.aff b 32 1 1)
  let a150 := a149.times (Pack.aff b 8 1 1)
  let a151 := a150.times (Pack.aff b 1 1 1)
  let a152 := a146.minus a151
  let a153 := Pack.const ratioP
  let a154 := a153.times a7
  let a155 := a2.minus a154
  let a156 := Pack.const 75001
  let a157 := Pack.const 1
  let a158 := a157.times a144
  let a159 := a156.times (Pack.const 2)
  let a160 := a159.times (Pack.aff b 2 1 1)
  let a161 := a160.minus a158
  let a162 := Pack.const flagB
  let a163 := a162.times a7
  let a164 := a78.times (Pack.const 2)
  let a165 := a164.times (Pack.aff b 2 1 1)
  let a166 := a165.minus a158
  let a167 := a163.times a166
  let a168 := a161.times (Pack.const 100000)
  let a169 := a168.plus a167
  let a170 := a155.times a169
  let a171 := a170.times (Pack.const 5000000000000000000000000)
  let a172 := a171.times (Pack.aff b 160 1 1)
  let a173 := a172.times (Pack.aff b 160 1 1)
  let a174 := a173.times (Pack.aff b 32 1 1)
  let a175 := a174.times (Pack.aff b 32 1 1)
  let a176 := a175.times (Pack.aff b 8 1 1)
  let a177 := a176.times (Pack.aff b 8 1 1)
  let a178 := a177.times (Pack.aff b 1 1 1)
  let a179 := a152.minus a178
  let a180 := a19.times a19
  let a181 := Pack.const flagI
  let a182 := a181.times a7
  let a183 := a180.times a182
  let a184 := a183.times (Pack.const 1000000000000000)
  let a185 := a184.times (Pack.aff b 8 1 1)
  let a186 := a185.times (Pack.aff b 8 1 1)
  let a187 := a186.times (Pack.aff b 2 1 1)
  let a188 := a187.times (Pack.aff b 1 1 1)
  let a189 := a179.minus a188
  let a190 := a18.times a189
  let a191 := a89.times (Pack.const 10000000000000000000000000)
  let a192 := a191.times (Pack.aff b 160 1 1)
  let a193 := a192.times (Pack.aff b 8 1 1)
  let a194 := a193.times (Pack.aff b 8 1 1)
  let a195 := a194.times (Pack.aff b 2 1 1)
  let a196 := a195.plus a190
  let a197 := Pack.aff b 4 (B 3).1 (B 3).2
  let a198 := a10.times (Pack.const 100000)
  let a199 := a198.times (Pack.aff b 32 1 1)
  let a200 := a199.plus a139
  let a201 := a197.times a200
  let a202 := a196.times (Pack.aff b 4 1 1)
  let a203 := a201.times (Pack.const 1000000000000000000000000000000)
  let a204 := a203.times (Pack.aff b 160 1 1)
  let a205 := a204.times (Pack.aff b 160 1 1)
  let a206 := a205.times (Pack.aff b 160 1 1)
  let a207 := a206.times (Pack.aff b 32 1 1)
  let a208 := a207.times (Pack.aff b 8 1 1)
  let a209 := a208.times (Pack.aff b 8 1 1)
  let a210 := a209.times (Pack.aff b 2 1 1)
  let a211 := a210.times (Pack.aff b 1 1 1)
  let a212 := a202.plus a211
  let a213 := a27.times a212
  let a214 := a18.times a154
  let a215 := a214.times a17
  let a216 := a215.times a19
  let a217 := a216.times a22
  let a218 := a2.times (Pack.aff b 2 1 1)
  let a219 := a218.minus a144
  let a220 := a217.times a219
  let a221 := a197.times a154
  let a222 := a221.times a10
  let a223 := a222.times a19
  let a224 := a223.times a12
  let a225 := a220.times (Pack.aff b 4 1 1)
  let a226 := a224.times (Pack.const 100000)
  let a227 := a226.times (Pack.aff b 160 1 1)
  let a228 := a227.times (Pack.aff b 8 1 1)
  let a229 := a228.times (Pack.aff b 2 1 1)
  let a230 := a225.plus a229
  let a231 := a230.times (Pack.const 1000000000000000000000000000000)
  let a232 := a231.times (Pack.aff b 160 1 1)
  let a233 := a232.times (Pack.aff b 160 1 1)
  let a234 := a233.times (Pack.aff b 32 1 1)
  let a235 := a234.times (Pack.aff b 32 1 1)
  let a236 := a235.times (Pack.aff b 8 1 1)
  let a237 := a236.times (Pack.aff b 8 1 1)
  let a238 := a237.times (Pack.aff b 1 1 1)
  let a239 := a213.minus a238
  let a240 := a4.times a239
  let a241 := a27.times a197
  let a242 := a241.times a62
  let a243 := Pack.const rateU
  let a244 := a243.times a7
  let a245 := a59.minus a18
  let a246 := a244.times a245
  let a247 := a246.times a1
  let a248 := a69.plus a247
  let a249 := a19.times a104
  let a250 := a248.times (Pack.const 10000000000)
  let a251 := a250.times (Pack.aff b 160 1 1)
  let a252 := a251.times (Pack.aff b 32 1 1)
  let a253 := a252.times (Pack.aff b 8 1 1)
  let a254 := a253.plus a249
  let a255 := a242.times a254
  let a256 := a255.times (Pack.const 1000000000000000)
  let a257 := a256.times (Pack.aff b 160 1 1)
  let a258 := a257.times (Pack.aff b 32 1 1)
  let a259 := a258.times (Pack.aff b 8 1 1)
  let a260 := a259.times (Pack.aff b 2 1 1)
  let a261 := a260.times (Pack.aff b 1 1 1)
  let a262 := a240.minus a261
  Pack.pass b 800 a262

lemma single_ok (rateY bandB ratioQ flagL rateM rateS rateX shiftX flagH rateR ratioP flagB flagI rateU : ℕ) : Proves 6 100000 (single rateY bandB ratioQ flagL rateM rateS rateX shiftX flagH rateR ratioP flagB flagI rateU) (fun u => 0 ≤ (1+u 1)*(((1+2*(↑(rateY)*0.00001))*(↑(bandB)*0.00001)*u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(↑(bandB)*0.00001-u 2))*(↑(flagL)*0.00001*(0.35*u 1*u 1+1.25*u 5*u 1+0.009*u 5)-(1-↑(flagL)*0.00001)*0.0097*(↑(rateM)*0.00001)+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-2*(↑(rateY)*0.00001)*(1-0.24999*u 0)+u 0*(↑(rateS)*0.00001*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2))*(2*(1-(1+1.09*u 5)*u 2-↑(flagH)*0.00001*(u 0-1)*u 1)-↑(rateR)*0.00001*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2)))-(↑(rateS)*0.00001*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2))-↑(rateY)*0.00001-↑(rateM)*0.00001*u 1)*u 4-(1-↑(ratioP)*0.00001)*(0.75001-0.5*u 4+↑(flagB)*0.00001*(0.24999-0.5*u 4))-u 0*u 1*(u 0*u 1)*(↑(flagI)*0.00001))+u 3*(1+2*(↑(rateY)*0.00001)+↑(rateM)*0.00001*u 1))-(u 0*(↑(ratioP)*0.00001)*(↑(ratioQ)*0.00001)*(u 0*u 1)*(↑(bandB)*0.00001-u 2)*(1-u 4)+u 3*(↑(ratioP)*0.00001)*(1+2*(↑(rateY)*0.00001))*(u 0*u 1)*(↑(bandB)*0.00001)))-((1+2*(↑(rateY)*0.00001))*(↑(bandB)*0.00001)*u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(↑(bandB)*0.00001-u 2))*u 3*(↑(rateS)*0.00001)*(1+↑(rateU)*0.00001*(1-u 0)*u 1+u 0*u 1*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2)))) := by
  intro u B hx hc
  let s : Fin 6 → ℕ := ![160,32,8,4,2,1]
  let b := 284
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := Cert.atom (x:=t) (s:=s) (b:=b) rateY 1 (↑rateY) (by simp)
  have p7 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p8 := p6.mul p7
  have p9 := p5.mul p8
  have p10 := p2.add p9 (by decide +kernel)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) bandB 1 (↑bandB) (by simp)
  have p12 := p11.mul p7
  have p13 := p10.mul p12
  have p14 := hr 2
  have p15 := p13.mul p14
  have p16 := Cert.atom (x:=t) (s:=s) (b:=b) ratioQ 1 (↑ratioQ) (by simp)
  have p17 := p16.mul p7
  have p18 := hr 0
  have p19 := p18.mul p1
  have p20 := p17.mul p19
  have p21 := p12.lift 2
  have p22 := p21.sub p14 (by decide +kernel)
  have p23 := p20.mul p22
  have p24 := p15.scale 100000
  have p25 := p24.lift 0
  have p26 := p25.lift 1
  have p27 := p26.add p23 (by decide +kernel)
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) flagL 1 (↑flagL) (by simp)
  have p29 := p28.mul p7
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) 7 20 0.35 (by norm_num)
  have p31 := p30.mul p1
  have p32 := p31.mul p1
  have p33 := Cert.atom (x:=t) (s:=s) (b:=b) 5 4 1.25 (by norm_num)
  have p34 := hr 5
  have p35 := p33.mul p34
  have p36 := p35.mul p1
  have p37 := p32.lift 5
  have p38 := p36.scale 5
  have p39 := p38.lift 1
  have p40 := p37.add p39 (by decide +kernel)
  have p41 := Cert.atom (x:=t) (s:=s) (b:=b) 9 1000 0.009 (by norm_num)
  have p42 := p41.mul p34
  have p43 := p42.scale 2000
  have p44 := p43.lift 1
  have p45 := p44.lift 1
  have p46 := p40.add p45 (by decide +kernel)
  have p47 := p29.mul p46
  have p48 := p2.sub p29 (by decide +kernel)
  have p49 := Cert.atom (x:=t) (s:=s) (b:=b) 97 10000 0.0097 (by norm_num)
  have p50 := p48.mul p49
  have p51 := Cert.atom (x:=t) (s:=s) (b:=b) rateM 1 (↑rateM) (by simp)
  have p52 := p51.mul p7
  have p53 := p50.mul p52
  have p54 := p53.scale 200
  have p55 := p54.lift 1
  have p56 := p55.lift 1
  have p57 := p56.lift 5
  have p58 := p47.sub p57 (by decide +kernel)
  have p59 := p2.lift 0
  have p60 := p18.sub p59 (by decide +kernel)
  have p61 := Cert.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p62 := p61.mul p7
  have p63 := p4.scale 100000
  have p64 := p63.lift 0
  have p65 := p64.sub p19 (by decide +kernel)
  have p66 := p62.mul p65
  have p67 := p0.scale 1000000000000000
  have p68 := p67.lift 0
  have p69 := p68.lift 1
  have p70 := p69.sub p66 (by decide +kernel)
  have p71 := p60.mul p70
  have p72 := p58.scale 5000
  have p73 := p72.lift 0
  have p74 := p73.lift 0
  have p75 := p71.lift 1
  have p76 := p75.lift 5
  have p77 := p74.add p76 (by decide +kernel)
  have p78 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p79 := p78.mul p18
  have p80 := p0.scale 10000000000
  have p81 := p80.lift 0
  have p82 := p81.sub p79 (by decide +kernel)
  have p83 := p9.mul p82
  have p84 := p83.scale 100000
  have p85 := p84.lift 0
  have p86 := p85.lift 1
  have p87 := p86.lift 1
  have p88 := p87.lift 5
  have p89 := p77.sub p88 (by decide +kernel)
  have p90 := Cert.atom (x:=t) (s:=s) (b:=b) rateX 1 (↑rateX) (by simp)
  have p91 := p90.mul p7
  have p92 := Cert.atom (x:=t) (s:=s) (b:=b) shiftX 1 (↑shiftX) (by simp)
  have p93 := p92.mul p7
  have p94 := p65.lift 2
  have p95 := p14.scale 100000
  have p96 := p95.lift 0
  have p97 := p96.lift 1
  have p98 := p94.sub p97 (by decide +kernel)
  have p99 := p93.mul p98
  have p100 := p91.scale 10000000000
  have p101 := p100.lift 0
  have p102 := p101.lift 1
  have p103 := p102.lift 2
  have p104 := p103.add p99 (by decide +kernel)
  have p105 := p62.mul p104
  have p106 := Cert.atom (x:=t) (s:=s) (b:=b) 109 100 1.09 (by norm_num)
  have p107 := p106.mul p34
  have p108 := p0.scale 10000000
  have p109 := p108.lift 5
  have p110 := p109.add p107 (by decide +kernel)
  have p111 := p110.mul p14
  have p112 := p0.scale 1000000000000
  have p113 := p112.lift 2
  have p114 := p113.lift 5
  have p115 := p114.sub p111 (by decide +kernel)
  have p116 := Cert.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p117 := p116.mul p7
  have p118 := p117.mul p60
  have p119 := p118.mul p1
  have p120 := p115.scale 1000
  have p121 := p120.lift 0
  have p122 := p121.lift 1
  have p123 := p119.lift 2
  have p124 := p123.lift 5
  have p125 := p122.sub p124 (by decide +kernel)
  have p126 := p5.mul p125
  have p127 := Cert.atom (x:=t) (s:=s) (b:=b) rateR 1 (↑rateR) (by simp)
  have p128 := p127.mul p7
  have p129 := p128.mul p104
  have p130 := p126.scale 100000
  have p131 := p129.lift 5
  have p132 := p130.sub p131 (by decide +kernel)
  have p133 := p105.mul p132
  have p134 := p8.scale 1000000000000000
  have p135 := p134.lift 0
  have p136 := p135.lift 1
  have p137 := p136.lift 2
  have p138 := p105.sub p137 (by decide +kernel)
  have p139 := p52.mul p1
  have p140 := p139.scale 10000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 2
  have p143 := p138.sub p142 (by decide +kernel)
  have p144 := hr 4
  have p145 := p143.mul p144
  have p146 := p133.lift 4
  have p147 := p145.scale 1000000000000000
  have p148 := p147.lift 0
  have p149 := p148.lift 1
  have p150 := p149.lift 2
  have p151 := p150.lift 5
  have p152 := p146.sub p151 (by decide +kernel)
  have p153 := Cert.atom (x:=t) (s:=s) (b:=b) ratioP 1 (↑ratioP) (by simp)
  have p154 := p153.mul p7
  have p155 := p2.sub p154 (by decide +kernel)
  have p156 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p157 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p158 := p157.mul p144
  have p159 := p156.scale 2
  have p160 := p159.lift 4
  have p161 := p160.sub p158 (by decide +kernel)
  have p162 := Cert.atom (x:=t) (s:=s) (b:=b) flagB 1 (↑flagB) (by simp)
  have p163 := p162.mul p7
  have p164 := p78.scale 2
  have p165 := p164.lift 4
  have p166 := p165.sub p158 (by decide +kernel)
  have p167 := p163.mul p166
  have p168 := p161.scale 100000
  have p169 := p168.add p167 (by decide +kernel)
  have p170 := p155.mul p169
  have p171 := p170.scale 5000000000000000000000000
  have p172 := p171.lift 0
  have p173 := p172.lift 0
  have p174 := p173.lift 1
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p176.lift 2
  have p178 := p177.lift 5
  have p179 := p152.sub p178 (by decide +kernel)
  have p180 := p19.mul p19
  have p181 := Cert.atom (x:=t) (s:=s) (b:=b) flagI 1 (↑flagI) (by simp)
  have p182 := p181.mul p7
  have p183 := p180.mul p182
  have p184 := p183.scale 1000000000000000
  have p185 := p184.lift 2
  have p186 := p185.lift 2
  have p187 := p186.lift 4
  have p188 := p187.lift 5
  have p189 := p179.sub p188 (by decide +kernel)
  have p190 := p18.mul p189
  have p191 := p89.scale 10000000000000000000000000
  have p192 := p191.lift 0
  have p193 := p192.lift 2
  have p194 := p193.lift 2
  have p195 := p194.lift 4
  have p196 := p195.add p190 (by decide +kernel)
  have p197 := hr 3
  have p198 := p10.scale 100000
  have p199 := p198.lift 1
  have p200 := p199.add p139 (by decide +kernel)
  have p201 := p197.mul p200
  have p202 := p196.lift 3
  have p203 := p201.scale 1000000000000000000000000000000
  have p204 := p203.lift 0
  have p205 := p204.lift 0
  have p206 := p205.lift 0
  have p207 := p206.lift 1
  have p208 := p207.lift 2
  have p209 := p208.lift 2
  have p210 := p209.lift 4
  have p211 := p210.lift 5
  have p212 := p202.add p211 (by decide +kernel)
  have p213 := p27.mul p212
  have p214 := p18.mul p154
  have p215 := p214.mul p17
  have p216 := p215.mul p19
  have p217 := p216.mul p22
  have p218 := p2.lift 4
  have p219 := p218.sub p144 (by decide +kernel)
  have p220 := p217.mul p219
  have p221 := p197.mul p154
  have p222 := p221.mul p10
  have p223 := p222.mul p19
  have p224 := p223.mul p12
  have p225 := p220.lift 3
  have p226 := p224.scale 100000
  have p227 := p226.lift 0
  have p228 := p227.lift 2
  have p229 := p228.lift 4
  have p230 := p225.add p229 (by decide +kernel)
  have p231 := p230.scale 1000000000000000000000000000000
  have p232 := p231.lift 0
  have p233 := p232.lift 0
  have p234 := p233.lift 1
  have p235 := p234.lift 1
  have p236 := p235.lift 2
  have p237 := p236.lift 2
  have p238 := p237.lift 5
  have p239 := p213.sub p238 (by decide +kernel)
  have p240 := p4.mul p239
  have p241 := p27.mul p197
  have p242 := p241.mul p62
  have p243 := Cert.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p244 := p243.mul p7
  have p245 := p59.sub p18 (by decide +kernel)
  have p246 := p244.mul p245
  have p247 := p246.mul p1
  have p248 := p69.add p247 (by decide +kernel)
  have p249 := p19.mul p104
  have p250 := p248.scale 10000000000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p253.add p249 (by decide +kernel)
  have p255 := p242.mul p254
  have p256 := p255.scale 1000000000000000
  have p257 := p256.lift 0
  have p258 := p257.lift 1
  have p259 := p258.lift 2
  have p260 := p259.lift 4
  have p261 := p260.lift 5
  have p262 := p240.sub p261 (by decide +kernel)
  refine p262.yes (m:=800) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=160) rfl ?_
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sweep (rateS flagL rateM rateY flagH rateR rateU : ℕ) (B : Block 6) : Bool :=
  let b := 283
  let a0 := Pack.const 1
  let a1 := Pack.aff b 16 (B 1).1 (B 1).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 16 1 1)
  let a4 := a3.plus a1
  let a5 := Pack.const rateS
  let a6 := Pack.const 1
  let a7 := a5.times a6
  let a8 := Pack.aff b 4 (B 2).1 (B 2).2
  let a9 := Pack.aff b 96 (B 0).1 (B 0).2
  let a10 := a9.times a1
  let a11 := a2.times (Pack.aff b 4 1 1)
  let a12 := a11.minus a8
  let a13 := a10.times a12
  let a14 := a8.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 96 1 1)
  let a16 := a15.times (Pack.aff b 16 1 1)
  let a17 := a16.plus a13
  let a18 := a7.times a17
  let a19 := Pack.const flagL
  let a20 := a19.times a6
  let a21 := Pack.const 7
  let a22 := a21.times a1
  let a23 := a22.times a1
  let a24 := Pack.const 5
  let a25 := Pack.aff b 1 (B 5).1 (B 5).2
  let a26 := a24.times a25
  let a27 := a26.times a1
  let a28 := a23.times (Pack.aff b 1 1 1)
  let a29 := a27.times (Pack.const 5)
  let a30 := a29.times (Pack.aff b 16 1 1)
  let a31 := a28.plus a30
  let a32 := Pack.const 9
  let a33 := a32.times a25
  let a34 := a33.times (Pack.const 2000)
  let a35 := a34.times (Pack.aff b 16 1 1)
  let a36 := a35.times (Pack.aff b 16 1 1)
  let a37 := a31.plus a36
  let a38 := a20.times a37
  let a39 := a2.minus a20
  let a40 := Pack.const 97
  let a41 := a39.times a40
  let a42 := Pack.const rateM
  let a43 := a42.times a6
  let a44 := a41.times a43
  let a45 := a44.times (Pack.const 200)
  let a46 := a45.times (Pack.aff b 16 1 1)
  let a47 := a46.times (Pack.aff b 16 1 1)
  let a48 := a47.times (Pack.aff b 1 1 1)
  let a49 := a38.minus a48
  let a50 := a2.times (Pack.aff b 96 1 1)
  let a51 := a9.minus a50
  let a52 := a4.times (Pack.const 100000)
  let a53 := a52.times (Pack.aff b 96 1 1)
  let a54 := a53.minus a10
  let a55 := a7.times a54
  let a56 := a0.times (Pack.const 1000000000000000)
  let a57 := a56.times (Pack.aff b 96 1 1)
  let a58 := a57.times (Pack.aff b 16 1 1)
  let a59 := a58.minus a55
  let a60 := a51.times a59
  let a61 := a49.times (Pack.const 5000)
  let a62 := a61.times (Pack.aff b 96 1 1)
  let a63 := a62.times (Pack.aff b 96 1 1)
  let a64 := a60.times (Pack.aff b 16 1 1)
  let a65 := a64.times (Pack.aff b 1 1 1)
  let a66 := a63.plus a65
  let a67 := Pack.const 2
  let a68 := Pack.const rateY
  let a69 := a68.times a6
  let a70 := a67.times a69
  let a71 := Pack.const 24999
  let a72 := a71.times a9
  let a73 := a0.times (Pack.const 10000000000)
  let a74 := a73.times (Pack.aff b 96 1 1)
  let a75 := a74.minus a72
  let a76 := a70.times a75
  let a77 := a76.times (Pack.const 100000)
  let a78 := a77.times (Pack.aff b 96 1 1)
  let a79 := a78.times (Pack.aff b 16 1 1)
  let a80 := a79.times (Pack.aff b 16 1 1)
  let a81 := a80.times (Pack.aff b 1 1 1)
  let a82 := a66.minus a81
  let a83 := Pack.aff b 2 (B 3).1 (B 3).2
  let a84 := a43.times a1
  let a85 := a73.times (Pack.aff b 16 1 1)
  let a86 := a85.plus a84
  let a87 := a83.times a86
  let a88 := a82.times (Pack.aff b 2 1 1)
  let a89 := a87.times (Pack.const 100000)
  let a90 := a89.times (Pack.aff b 96 1 1)
  let a91 := a90.times (Pack.aff b 96 1 1)
  let a92 := a91.times (Pack.aff b 16 1 1)
  let a93 := a92.times (Pack.aff b 1 1 1)
  let a94 := a88.plus a93
  let a95 := a17.times a94
  let a96 := a9.times a13
  let a97 := a96.times (Pack.const 1000000000000000)
  let a98 := a97.times (Pack.aff b 96 1 1)
  let a99 := a98.times (Pack.aff b 16 1 1)
  let a100 := a99.times (Pack.aff b 16 1 1)
  let a101 := a100.times (Pack.aff b 2 1 1)
  let a102 := a101.times (Pack.aff b 1 1 1)
  let a103 := a95.minus a102
  let a104 := a83.times a10
  let a105 := a104.times (Pack.const 100000000000000000000)
  let a106 := a105.times (Pack.aff b 96 1 1)
  let a107 := a106.times (Pack.aff b 96 1 1)
  let a108 := a107.times (Pack.aff b 16 1 1)
  let a109 := a108.times (Pack.aff b 16 1 1)
  let a110 := a109.times (Pack.aff b 4 1 1)
  let a111 := a110.times (Pack.aff b 1 1 1)
  let a112 := a103.minus a111
  let a113 := a18.times a112
  let a114 := a84.times a17
  let a115 := a13.times (Pack.const 10000000000)
  let a116 := a115.times (Pack.aff b 16 1 1)
  let a117 := a116.plus a114
  let a118 := a9.times a117
  let a119 := Pack.const 109
  let a120 := a119.times a25
  let a121 := a0.times (Pack.const 10000000)
  let a122 := a121.times (Pack.aff b 1 1 1)
  let a123 := a122.plus a120
  let a124 := a123.times a8
  let a125 := a0.times (Pack.const 1000000000000)
  let a126 := a125.times (Pack.aff b 4 1 1)
  let a127 := a126.times (Pack.aff b 1 1 1)
  let a128 := a127.minus a124
  let a129 := Pack.const flagH
  let a130 := a129.times a6
  let a131 := a130.times a51
  let a132 := a131.times a1
  let a133 := a128.times (Pack.const 1000)
  let a134 := a133.times (Pack.aff b 96 1 1)
  let a135 := a134.times (Pack.aff b 16 1 1)
  let a136 := a132.times (Pack.aff b 4 1 1)
  let a137 := a136.times (Pack.aff b 1 1 1)
  let a138 := a135.minus a137
  let a139 := a67.times a138
  let a140 := a139.times a18
  let a141 := Pack.const rateR
  let a142 := a141.times a6
  let a143 := a142.times a117
  let a144 := a143.times (Pack.const 100000)
  let a145 := a144.times (Pack.aff b 96 1 1)
  let a146 := a145.times (Pack.aff b 4 1 1)
  let a147 := a146.times (Pack.aff b 1 1 1)
  let a148 := a140.minus a147
  let a149 := a118.times a148
  let a150 := a113.times (Pack.const 10000000000)
  let a151 := a150.times (Pack.aff b 4 1 1)
  let a152 := a149.times (Pack.aff b 2 1 1)
  let a153 := a151.plus a152
  let a154 := a4.times a153
  let a155 := a83.times a7
  let a156 := a155.times a17
  let a157 := Pack.const rateU
  let a158 := a157.times a6
  let a159 := a50.minus a9
  let a160 := a158.times a159
  let a161 := a160.times a1
  let a162 := a58.plus a161
  let a163 := a18.times a162
  let a164 := a10.times a117
  let a165 := a163.times (Pack.aff b 16 1 1)
  let a166 := a165.plus a164
  let a167 := a156.times a166
  let a168 := a167.times (Pack.const 10000000000)
  let a169 := a168.times (Pack.aff b 96 1 1)
  let a170 := a169.times (Pack.aff b 16 1 1)
  let a171 := a170.times (Pack.aff b 4 1 1)
  let a172 := a171.times (Pack.aff b 1 1 1)
  let a173 := a154.minus a172
  Pack.pass b 480 a173

lemma sweep_ok (rateS flagL rateM rateY flagH rateR rateU : ℕ) : Proves 6 100000 (sweep rateS flagL rateM rateY flagH rateR rateU) (fun u => 0 ≤ (1+u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*((u 2+u 0*u 1*(1-u 2))*(↑(flagL)*0.00001*(0.35*u 1*u 1+1.25*u 5*u 1+0.009*u 5)-(1-↑(flagL)*0.00001)*0.0097*(↑(rateM)*0.00001)+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-2*(↑(rateY)*0.00001)*(1-0.24999*u 0)+u 3*(1+↑(rateM)*0.00001*u 1))-u 0*(u 0*u 1*(1-u 2))-u 3*(u 0*u 1))+u 0*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2)))*(2*(1-(1+1.09*u 5)*u 2-↑(flagH)*0.00001*(u 0-1)*u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2)))-↑(rateR)*0.00001*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2)))))-u 3*(↑(rateS)*0.00001)*(u 2+u 0*u 1*(1-u 2))*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1+↑(rateU)*0.00001*(1-u 0)*u 1)+u 0*u 1*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2))))) := by
  intro u B hx hc
  let s : Fin 6 → ℕ := ![96,16,4,2,2,1]
  let b := 283
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p6 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p7 := p5.mul p6
  have p8 := hr 2
  have p9 := hr 0
  have p10 := p9.mul p1
  have p11 := p2.lift 2
  have p12 := p11.sub p8 (by decide +kernel)
  have p13 := p10.mul p12
  have p14 := p8.scale 10000000000
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p13 (by decide +kernel)
  have p18 := p7.mul p17
  have p19 := Cert.atom (x:=t) (s:=s) (b:=b) flagL 1 (↑flagL) (by simp)
  have p20 := p19.mul p6
  have p21 := Cert.atom (x:=t) (s:=s) (b:=b) 7 20 0.35 (by norm_num)
  have p22 := p21.mul p1
  have p23 := p22.mul p1
  have p24 := Cert.atom (x:=t) (s:=s) (b:=b) 5 4 1.25 (by norm_num)
  have p25 := hr 5
  have p26 := p24.mul p25
  have p27 := p26.mul p1
  have p28 := p23.lift 5
  have p29 := p27.scale 5
  have p30 := p29.lift 1
  have p31 := p28.add p30 (by decide +kernel)
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 9 1000 0.009 (by norm_num)
  have p33 := p32.mul p25
  have p34 := p33.scale 2000
  have p35 := p34.lift 1
  have p36 := p35.lift 1
  have p37 := p31.add p36 (by decide +kernel)
  have p38 := p20.mul p37
  have p39 := p2.sub p20 (by decide +kernel)
  have p40 := Cert.atom (x:=t) (s:=s) (b:=b) 97 10000 0.0097 (by norm_num)
  have p41 := p39.mul p40
  have p42 := Cert.atom (x:=t) (s:=s) (b:=b) rateM 1 (↑rateM) (by simp)
  have p43 := p42.mul p6
  have p44 := p41.mul p43
  have p45 := p44.scale 200
  have p46 := p45.lift 1
  have p47 := p46.lift 1
  have p48 := p47.lift 5
  have p49 := p38.sub p48 (by decide +kernel)
  have p50 := p2.lift 0
  have p51 := p9.sub p50 (by decide +kernel)
  have p52 := p4.scale 100000
  have p53 := p52.lift 0
  have p54 := p53.sub p10 (by decide +kernel)
  have p55 := p7.mul p54
  have p56 := p0.scale 1000000000000000
  have p57 := p56.lift 0
  have p58 := p57.lift 1
  have p59 := p58.sub p55 (by decide +kernel)
  have p60 := p51.mul p59
  have p61 := p49.scale 5000
  have p62 := p61.lift 0
  have p63 := p62.lift 0
  have p64 := p60.lift 1
  have p65 := p64.lift 5
  have p66 := p63.add p65 (by decide +kernel)
  have p67 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p68 := Cert.atom (x:=t) (s:=s) (b:=b) rateY 1 (↑rateY) (by simp)
  have p69 := p68.mul p6
  have p70 := p67.mul p69
  have p71 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p72 := p71.mul p9
  have p73 := p0.scale 10000000000
  have p74 := p73.lift 0
  have p75 := p74.sub p72 (by decide +kernel)
  have p76 := p70.mul p75
  have p77 := p76.scale 100000
  have p78 := p77.lift 0
  have p79 := p78.lift 1
  have p80 := p79.lift 1
  have p81 := p80.lift 5
  have p82 := p66.sub p81 (by decide +kernel)
  have p83 := hr 3
  have p84 := p43.mul p1
  have p85 := p73.lift 1
  have p86 := p85.add p84 (by decide +kernel)
  have p87 := p83.mul p86
  have p88 := p82.lift 3
  have p89 := p87.scale 100000
  have p90 := p89.lift 0
  have p91 := p90.lift 0
  have p92 := p91.lift 1
  have p93 := p92.lift 5
  have p94 := p88.add p93 (by decide +kernel)
  have p95 := p17.mul p94
  have p96 := p9.mul p13
  have p97 := p96.scale 1000000000000000
  have p98 := p97.lift 0
  have p99 := p98.lift 1
  have p100 := p99.lift 1
  have p101 := p100.lift 3
  have p102 := p101.lift 5
  have p103 := p95.sub p102 (by decide +kernel)
  have p104 := p83.mul p10
  have p105 := p104.scale 100000000000000000000
  have p106 := p105.lift 0
  have p107 := p106.lift 0
  have p108 := p107.lift 1
  have p109 := p108.lift 1
  have p110 := p109.lift 2
  have p111 := p110.lift 5
  have p112 := p103.sub p111 (by decide +kernel)
  have p113 := p18.mul p112
  have p114 := p84.mul p17
  have p115 := p13.scale 10000000000
  have p116 := p115.lift 1
  have p117 := p116.add p114 (by decide +kernel)
  have p118 := p9.mul p117
  have p119 := Cert.atom (x:=t) (s:=s) (b:=b) 109 100 1.09 (by norm_num)
  have p120 := p119.mul p25
  have p121 := p0.scale 10000000
  have p122 := p121.lift 5
  have p123 := p122.add p120 (by decide +kernel)
  have p124 := p123.mul p8
  have p125 := p0.scale 1000000000000
  have p126 := p125.lift 2
  have p127 := p126.lift 5
  have p128 := p127.sub p124 (by decide +kernel)
  have p129 := Cert.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p130 := p129.mul p6
  have p131 := p130.mul p51
  have p132 := p131.mul p1
  have p133 := p128.scale 1000
  have p134 := p133.lift 0
  have p135 := p134.lift 1
  have p136 := p132.lift 2
  have p137 := p136.lift 5
  have p138 := p135.sub p137 (by decide +kernel)
  have p139 := p67.mul p138
  have p140 := p139.mul p18
  have p141 := Cert.atom (x:=t) (s:=s) (b:=b) rateR 1 (↑rateR) (by simp)
  have p142 := p141.mul p6
  have p143 := p142.mul p117
  have p144 := p143.scale 100000
  have p145 := p144.lift 0
  have p146 := p145.lift 2
  have p147 := p146.lift 5
  have p148 := p140.sub p147 (by decide +kernel)
  have p149 := p118.mul p148
  have p150 := p113.scale 10000000000
  have p151 := p150.lift 2
  have p152 := p149.lift 3
  have p153 := p151.add p152 (by decide +kernel)
  have p154 := p4.mul p153
  have p155 := p83.mul p7
  have p156 := p155.mul p17
  have p157 := Cert.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p158 := p157.mul p6
  have p159 := p50.sub p9 (by decide +kernel)
  have p160 := p158.mul p159
  have p161 := p160.mul p1
  have p162 := p58.add p161 (by decide +kernel)
  have p163 := p18.mul p162
  have p164 := p10.mul p117
  have p165 := p163.lift 1
  have p166 := p165.add p164 (by decide +kernel)
  have p167 := p156.mul p166
  have p168 := p167.scale 10000000000
  have p169 := p168.lift 0
  have p170 := p169.lift 1
  have p171 := p170.lift 2
  have p172 := p171.lift 5
  have p173 := p154.sub p172 (by decide +kernel)
  refine p173.yes (m:=480) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=96) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Rule where
  S : ℕ
  M : ℕ
  Y : ℕ
  B : ℕ
  R : ℕ
  H : ℕ
  U : ℕ
  L : ℕ

structure Move where
  P : ℕ
  Q : ℕ
  X : ℕ
  O : ℕ
  I : ℕ
  F : ℕ

def Rule.static (r : Rule) (g : Move) (B : Block 6) :=
  single r.Y r.B g.Q r.L r.M r.S g.X g.F r.H r.R g.P g.O g.I r.U B
def Rule.dynamic (r : Rule) (B : Block 6) :=
  sweep r.S r.L r.M r.Y r.H r.R r.U B

def Move.ok (g : Move) (r : Rule) (B : Block 6) : Bool :=
  decide (0 < g.Q ∧ g.P ≤ g.Q ∧ g.Q ≤ 100000 ∧ g.O ≤ 100000 ∧
    g.X + g.F ≤ 100000 ∧ (g.F = 0 ∨ 100000 ≤ (B 0).1) ∧ (r.L = 0 ∨ 0 < (B 2).1 ∨ 100000 ≤ g.I))

def Rule.check (r : Rule) (pick : ℕ → Move) (B : Block 6) (i : ℕ) : Bool :=
  match i with
  | 0 => decide (97000000 ≤ (B 1).1 * (B 3).1)
  | 1 => decide (10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1)
  | 2 => decide (r.Y = 0 ∧ r.B = 100000 ∧ 1000 ≤ (B 2).1 ∧
          98000 ≤ r.S ∧ r.M ≤ 46000) && r.dynamic B
  | j+3 => (pick j).ok r B && r.static (pick j) B

noncomputable section

def cv (x : ℕ) : ℝ := x*0.00001
theorem cv_n (x : ℕ) : 0 ≤ cv x := by unfold cv; positivity
theorem cv_one : cv 100000 = 1 := by norm_num [cv]
theorem cv_mono {u v : ℕ} (h : u ≤ v) : cv u ≤ cv v :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

def amount (s m Y L a z d : ℝ) :=
  L*(0.35*z*z+1.25*d*z+0.009*d)-(1-L)*0.0097*m+
    (a-1)*(1-s*(1+z-a*z))-2*Y*(1-0.24999*a)

def value (h a z t d : ℝ) := 1-(1+1.09*d)*t-h*(a-1)*z

def bar (o u : ℝ) := 0.75001-0.5*u+o*(0.24999-0.5*u)

def den (Y b a z t q : ℝ) := (1+2*Y)*b*t+q*(a*z)*(b-t)

def ticket (s m Y b R h U L a z t e u d p q x o i : ℝ) :=
  let D := den Y b a z t q
  (1+z)*(D*(amount s m Y L a z d+a*(s*x*(2*value h a z t d-R*x)-
    (s*x-Y-m*z)*u-(1-p)*bar o u-a*z*(a*z)*i)+e*(1+2*Y+m*z))-
     (a*p*q*(a*z)*(b-t)*(1-u)+e*p*(1+2*Y)*(a*z)*b))-
    D*e*s*(1+U*(1-a)*z+a*z*x)

def pace (s m Y R h U L a z t e d : ℝ) :=
  let w := a*z*(1-t)
  let D := t+w
  let X := w+m*z*D
  (1+z)*(s*D*(D*(amount s m Y L a z d+e*(1+m*z))-a*w-e*(a*z))+
     a*X*(2*value h a z t d*(s*D)-R*X))-e*s*D*(s*D*(1+U*(1-a)*z)+a*z*X)

theorem Rule.static_ok (r : Rule) (g : Move) :
    Proves 6 100000 (r.static g)
    (fun u => 0 ≤ ticket (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R)
      (cv r.H) (cv r.U) (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (cv g.P)
      (cv g.Q) (cv g.X+cv g.F*(1+u 1-u 0*u 1-u 2)) (cv g.O) (cv g.I)) :=
  single_ok r.Y r.B g.Q r.L r.M r.S g.X g.F r.H r.R g.P g.O g.I r.U

theorem Rule.dynamic_ok (r : Rule) :
    Proves 6 100000 r.dynamic
    (fun u => 0 ≤ pace (cv r.S) (cv r.M) (cv r.Y) (cv r.R)
      (cv r.H) (cv r.U) (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 5)) :=
  sweep_ok r.S r.L r.M r.Y r.H r.R r.U
end


def budRule : Rule := ⟨100000,46000,0,100000,100100,0,100000,100000⟩
def budBox : Block 6 := ![⟨0,100000⟩,⟨0,7800⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨100,625⟩]
def budMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,100000,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨0,100000,65000,0,0,0⟩,
    ⟨100000,100000,75000,0,0,0⟩,
    ⟨75000,75000,75000,0,0,0⟩,
    ⟨100000,100000,65000,0,0,0⟩,
    ⟨0,100000,75000,100000,100000,0⟩,
    ⟨25000,25000,75000,100000,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨0,100000,65000,100000,0,0⟩,
    ⟨25000,25000,65000,100000,0,0⟩,
    ⟨0,100000,65000,100000,100000,0⟩,
    ⟨50000,50000,65000,0,0,0⟩,
    ⟨50000,50000,50000,100000,0,0⟩,
    ⟨50000,50000,65000,100000,0,0⟩,
    ⟨75000,75000,40000,100000,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,25000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def budTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 4 50000
            (.fork 4 25000
              (.leaf 3)
              (.fork 2 3125
                (.leaf 3)
                (.fork 4 37500
                  (.fork 1 3900 (.fork 1 1950 (.leaf 4) (.leaf 5)) (.leaf 5))
                  (.fork 2 4687
                    (.fork 1 3900 (.fork 1 1950 (.leaf 4) (.fork 3 50000 (.leaf 4) (.leaf 0))) (.leaf 5))
                    (.fork 0 50000
                      (.fork 1 3900 (.fork 3 50000 (.leaf 4) (.fork 1 1950 (.leaf 4) (.leaf 0))) (.leaf 6))
                      (.fork 4 43750
                        (.fork 3 50000
                          (.fork 1 3900 (.leaf 7) (.fork 3 25000 (.leaf 8) (.leaf 0)))
                          (.fork 1 3900 (.fork 1 1950 (.leaf 7) (.leaf 0)) (.leaf 0)))
                        (.fork 3 50000
                          (.fork 1 3900 (.leaf 9) (.fork 3 25000 (.leaf 9) (.leaf 0)))
                          (.fork 1 3900 (.fork 1 1950 (.leaf 9) (.leaf 0)) (.leaf 0)))))))))
            (.fork 4 75000
              (.fork 4 62500
                (.fork 2 3125
                  (.leaf 10)
                  (.fork 4 56250
                    (.fork 2 4687
                      (.fork 1 3900 (.fork 1 1950 (.leaf 11) (.fork 3 50000 (.leaf 11) (.leaf 0))) (.leaf 12))
                      (.fork 0 50000
                        (.fork 1 3900 (.fork 3 50000 (.leaf 4) (.fork 1 1950 (.leaf 4) (.leaf 0))) (.leaf 13))
                        (.fork 3 50000
                          (.fork 1 3900 (.leaf 9) (.fork 3 25000 (.leaf 9) (.leaf 0)))
                          (.fork 1 3900 (.fork 1 1950 (.leaf 9) (.leaf 0)) (.leaf 0)))))
                    (.fork 1 3900 (.fork 1 1950 (.leaf 11) (.fork 3 50000 (.leaf 14) (.leaf 0))) (.leaf 13))))
                (.leaf 15))
              (.leaf 10)))
          (.fork 3 50000
            (.fork 4 50000
              (.fork 2 9375
                (.fork 0 50000 (.leaf 4) (.fork 1 3900 (.leaf 9) (.fork 3 25000 (.leaf 9) (.leaf 0))))
                (.leaf 16))
              (.fork 2 9375
                (.fork 0 50000 (.leaf 11) (.fork 1 3900 (.leaf 17) (.fork 3 25000 (.leaf 18) (.leaf 0))))
                (.leaf 18)))
            (.fork 1 3900 (.fork 1 1950 (.leaf 18) (.leaf 0)) (.leaf 0))))
        (.fork 3 50000
          (.fork 0 50000 (.leaf 19) (.leaf 2))
          (.fork 1 3900 (.fork 1 1950 (.leaf 19) (.leaf 0)) (.leaf 0))))
      (.fork 3 50000
        (.leaf 2)
        (.fork 1 3900
          (.fork 1 1950
            (.fork 2 37500
              (.fork 0 50000
                (.leaf 20)
                (.fork 4 50000
                  (.leaf 21)
                  (.fork 0 75000 (.leaf 22) (.fork 3 75000 (.leaf 22) (.fork 3 87500 (.leaf 22) (.leaf 1))))))
              (.fork 0 50000
                (.leaf 2)
                (.fork 4 50000
                  (.leaf 23)
                  (.fork 4 75000
                    (.leaf 22)
                    (.fork 3 75000
                      (.leaf 2)
                      (.fork 0 75000
                        (.fork 2 43750
                          (.fork 2 40625
                            (.leaf 22)
                            (.fork 2 42187
                              (.fork 5 362 (.leaf 22) (.fork 0 62500 (.leaf 22) (.fork 3 87500 (.leaf 22) (.leaf 1))))
                              (.fork 0 62500 (.leaf 22) (.fork 3 87500 (.leaf 22) (.leaf 1)))))
                          (.leaf 2))
                        (.fork 3 87500
                          (.fork 1 975
                            (.fork 3 81250
                              (.fork 0 87500
                                (.leaf 2)
                                (.fork 3 78125
                                  (.leaf 2)
                                  (.fork 3 79687
                                    (.fork 3 78906
                                      (.fork 2 43750 (.fork 2 40625 (.leaf 22) (.fork 0 93750 (.leaf 2) (.leaf 1))) (.leaf 2))
                                      (.leaf 1))
                                    (.leaf 1))))
                              (.fork 0 87500 (.fork 0 81250 (.fork 2 43750 (.leaf 22) (.leaf 2)) (.leaf 1)) (.leaf 1)))
                            (.fork 1 1462
                              (.fork 3 81250
                                (.fork 3 78125
                                  (.fork 0 87500
                                    (.leaf 2)
                                    (.fork 0 93750
                                      (.leaf 2)
                                      (.fork 1 1218
                                        (.fork 2 43750
                                          (.fork 2 40625 (.leaf 22) (.fork 2 42187 (.leaf 22) (.fork 2 42968 (.leaf 22) (.leaf 2))))
                                          (.leaf 2))
                                        (.fork 1 1340
                                          (.fork 5 362
                                            (.fork 0 96875 (.leaf 2) (.fork 3 76562 (.leaf 2) (.leaf 1)))
                                            (.fork 2 43750
                                              (.fork 4 87500
                                                (.leaf 22)
                                                (.fork 4 93750 (.leaf 22) (.fork 0 96875 (.leaf 2) (.fork 3 76562 (.leaf 2) (.leaf 1)))))
                                              (.fork 2 46875
                                                (.fork 4 87500 (.leaf 22) (.fork 0 96875 (.leaf 2) (.fork 3 76562 (.leaf 2) (.leaf 1))))
                                                (.leaf 2))))
                                          (.leaf 0)))))
                                  (.fork 0 87500
                                    (.fork 2 43750 (.fork 2 40625 (.leaf 22) (.leaf 2)) (.leaf 2))
                                    (.fork 3 79687
                                      (.fork 3 78906 (.fork 0 93750 (.fork 0 90625 (.leaf 2) (.leaf 1)) (.leaf 1)) (.leaf 1))
                                      (.leaf 1))))
                                (.fork 0 87500
                                  (.fork 0 81250 (.fork 3 84375 (.fork 0 78125 (.leaf 2) (.leaf 1)) (.leaf 1)) (.leaf 1))
                                  (.leaf 1)))
                              (.leaf 0)))
                          (.leaf 1))))))))
            (.leaf 0))
          (.leaf 0))))
    (.fork 0 50000
      (.leaf 2)
      (.fork 3 50000
        (.fork 2 75000
          (.leaf 2)
          (.fork 2 87500
            (.leaf 2)
            (.fork 2 93750
              (.fork 1 3900 (.leaf 2) (.leaf 2))
              (.fork 1 3900
                (.fork 0 75000
                  (.leaf 24)
                  (.fork 2 96875 (.fork 1 1950 (.leaf 2) (.leaf 2)) (.fork 1 1950 (.leaf 2) (.leaf 2))))
                (.leaf 2)))))
        (.fork 1 3900
          (.fork 1 1950
            (.fork 2 75000
              (.fork 0 75000
                (.leaf 2)
                (.fork 3 75000
                  (.leaf 2)
                  (.fork 3 87500
                    (.fork 2 62500
                      (.fork 4 50000
                        (.leaf 22)
                        (.fork 0 87500
                          (.leaf 2)
                          (.fork 3 81250
                            (.fork 1 975
                              (.leaf 2)
                              (.fork 1 1462
                                (.fork 2 56250 (.fork 0 93750 (.leaf 2) (.fork 3 78125 (.leaf 2) (.leaf 1))) (.leaf 2))
                                (.leaf 0)))
                            (.leaf 1))))
                      (.leaf 2))
                    (.leaf 1))))
              (.leaf 2))
            (.leaf 0))
          (.leaf 0)))))
theorem budRun : budTree.run (budRule.check budMove) budBox = true := by
  decide +kernel


def seedRule : Rule := ⟨98000,46000,0,100000,100100,100000,78000,100000⟩
def seedBox : Block 6 := ![⟨100000,135000⟩,⟨0,7800⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨100,625⟩]
def seedMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,100000,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨0,100000,65000,0,0,0⟩,
    ⟨25000,25000,85000,0,0,0⟩,
    ⟨0,100000,85000,0,0,0⟩,
    ⟨100000,100000,75000,0,0,0⟩,
    ⟨25000,25000,65000,0,0,0⟩,
    ⟨75000,75000,65000,0,0,0⟩,
    ⟨75000,75000,75000,0,0,0⟩,
    ⟨50000,50000,65000,0,0,0⟩,
    ⟨100000,100000,65000,0,0,0⟩,
    ⟨50000,50000,75000,0,0,0⟩,
    ⟨0,100000,75000,100000,100000,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨25000,25000,75000,100000,0,0⟩,
    ⟨0,100000,65000,100000,0,0⟩,
    ⟨25000,25000,65000,100000,0,0⟩,
    ⟨75000,75000,65000,100000,0,0⟩,
    ⟨50000,50000,65000,100000,0,0⟩,
    ⟨0,100000,65000,100000,100000,0⟩,
    ⟨0,100000,50000,100000,100000,0⟩,
    ⟨75000,75000,50000,100000,0,0⟩,
    ⟨100000,100000,25000,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def seedTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 4 50000
            (.fork 2 3125
              (.fork 2 1562
                (.leaf 3)
                (.fork 3 50000
                  (.fork 1 3900 (.leaf 4) (.fork 3 25000 (.fork 3 12500 (.leaf 5) (.leaf 6)) (.leaf 0)))
                  (.leaf 3)))
              (.fork 4 25000
                (.fork 3 50000 (.fork 3 25000 (.leaf 7) (.leaf 4)) (.leaf 8))
                (.fork 2 4687
                  (.fork 4 37500
                    (.fork 3 50000 (.fork 3 25000 (.leaf 5) (.leaf 4)) (.leaf 4))
                    (.fork 3 50000
                      (.fork 3 25000
                        (.fork 1 3900
                          (.leaf 9)
                          (.fork 0 117500
                            (.leaf 10)
                            (.fork 1 5850 (.leaf 11) (.fork 3 12500 (.leaf 12) (.fork 3 18750 (.leaf 13) (.leaf 0))))))
                        (.fork 1 3900
                          (.fork 0 117500 (.leaf 5) (.fork 2 3906 (.fork 1 1950 (.leaf 9) (.leaf 6)) (.leaf 14)))
                          (.leaf 0)))
                      (.fork 1 3900 (.fork 1 1950 (.leaf 5) (.leaf 0)) (.leaf 0))))
                  (.fork 4 37500
                    (.fork 3 50000
                      (.fork 3 25000 (.leaf 15) (.fork 1 3900 (.leaf 12) (.leaf 0)))
                      (.fork 1 3900 (.fork 3 75000 (.leaf 5) (.leaf 3)) (.leaf 0)))
                    (.fork 3 50000
                      (.fork 3 25000 (.leaf 11) (.fork 1 3900 (.leaf 14) (.leaf 0)))
                      (.fork 1 3900 (.fork 1 1950 (.leaf 14) (.leaf 0)) (.leaf 0)))))))
            (.fork 4 75000
              (.fork 2 3125
                (.fork 2 1562
                  (.leaf 16)
                  (.fork 3 50000
                    (.fork 1 3900 (.leaf 17) (.fork 3 25000 (.fork 3 12500 (.leaf 18) (.leaf 19)) (.leaf 0)))
                    (.leaf 16)))
                (.fork 4 62500
                  (.fork 4 56250
                    (.fork 2 4687
                      (.fork 3 50000
                        (.fork 3 25000
                          (.fork 1 3900
                            (.leaf 14)
                            (.fork 0 117500
                              (.leaf 20)
                              (.fork 1 5850 (.leaf 14) (.fork 3 12500 (.leaf 14) (.fork 3 18750 (.leaf 14) (.leaf 0))))))
                          (.fork 1 3900
                            (.fork 0 117500 (.leaf 18) (.fork 2 3906 (.fork 1 1950 (.leaf 14) (.leaf 19)) (.leaf 21)))
                            (.leaf 0)))
                        (.fork 1 3900 (.fork 1 1950 (.leaf 18) (.leaf 0)) (.leaf 0)))
                      (.fork 3 50000
                        (.fork 3 25000 (.leaf 14) (.fork 1 3900 (.leaf 14) (.leaf 0)))
                        (.fork 1 3900 (.fork 1 1950 (.leaf 14) (.leaf 0)) (.leaf 0))))
                    (.fork 2 4687
                      (.leaf 19)
                      (.fork 4 59375
                        (.fork 3 50000
                          (.fork 3 25000 (.leaf 14) (.fork 1 3900 (.leaf 21) (.leaf 0)))
                          (.fork 1 3900 (.fork 1 1950 (.leaf 22) (.leaf 0)) (.leaf 0)))
                        (.fork 3 50000 (.fork 3 25000 (.leaf 22) (.fork 1 3900 (.leaf 20) (.leaf 0))) (.leaf 23)))))
                  (.leaf 19)))
              (.leaf 24)))
          (.fork 3 50000
            (.fork 1 3900 (.leaf 22) (.fork 3 25000 (.leaf 2) (.leaf 0)))
            (.fork 1 3900 (.fork 1 1950 (.leaf 25) (.leaf 0)) (.leaf 0))))
        (.fork 3 50000 (.leaf 2) (.fork 1 3900 (.fork 1 1950 (.leaf 26) (.leaf 0)) (.leaf 0))))
      (.fork 3 50000 (.leaf 2) (.fork 1 3900 (.fork 1 1950 (.leaf 2) (.leaf 0)) (.leaf 0))))
    (.fork 3 50000
      (.fork 2 75000
        (.leaf 2)
        (.fork 2 87500
          (.leaf 2)
          (.fork 2 93750
            (.fork 1 3900 (.leaf 2) (.leaf 2))
            (.fork 1 3900
              (.fork 2 96875 (.fork 1 1950 (.leaf 2) (.leaf 2)) (.fork 1 1950 (.leaf 2) (.leaf 2)))
              (.leaf 2)))))
      (.fork 1 3900 (.leaf 2) (.leaf 0))))
theorem seedRun : seedTree.run (seedRule.check seedMove) seedBox = true := by
  decide +kernel


def stemRule : Rule := ⟨88000,200000,0,107900,100210,100000,78000,0⟩
def stemBox : Block 6 := ![⟨135000,300000⟩,⟨0,7800⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨100,625⟩]
def stemMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨4000,4000,65000,0,0,0⟩,
    ⟨1000,1000,75000,0,0,0⟩,
    ⟨7500,7500,65000,0,0,0⟩,
    ⟨4000,4000,75000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨4000,4000,65000,100000,0,0⟩,
    ⟨1000,1000,75000,100000,0,0⟩,
    ⟨7500,7500,65000,100000,0,0⟩,
    ⟨25000,25000,65000,0,0,0⟩,
    ⟨15000,15000,75000,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨25000,25000,55000,100000,0,0⟩,
    ⟨50000,50000,65000,0,0,0⟩,
    ⟨50000,50000,80000,0,0,0⟩,
    ⟨37500,37500,75000,0,0,0⟩,
    ⟨50000,50000,75000,0,0,0⟩,
    ⟨50000,50000,0,0,0,100000⟩,
    ⟨37500,37500,65000,0,0,0⟩,
    ⟨50000,50000,55000,100000,0,0⟩,
    ⟨100000,100000,65000,0,0,0⟩,
    ⟨100000,100000,0,0,0,100000⟩,
    ⟨75000,75000,0,0,0,100000⟩,
    ⟨62500,62500,0,0,0,100000⟩,
    ⟨75000,75000,55000,0,0,0⟩,
    ⟨62500,62500,40000,100000,0,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def stemTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 4 50000
              (.fork 2 1562
                (.fork 2 781 (.leaf 3) (.fork 1 3900 (.leaf 4) (.leaf 5)))
                (.fork 1 3900 (.leaf 6) (.fork 3 50000 (.leaf 7) (.leaf 0))))
              (.fork 2 1562
                (.fork 2 781 (.leaf 8) (.fork 3 50000 (.leaf 9) (.leaf 10)))
                (.fork 3 50000 (.leaf 11) (.leaf 9))))
            (.fork 4 50000
              (.fork 3 50000
                (.fork 1 3900
                  (.leaf 12)
                  (.fork 3 25000
                    (.fork 4 25000 (.fork 2 4687 (.leaf 13) (.fork 4 12500 (.leaf 13) (.leaf 14))) (.leaf 15))
                    (.leaf 0)))
                (.fork 0 217500 (.leaf 6) (.leaf 1)))
              (.fork 3 50000 (.leaf 16) (.leaf 11))))
          (.fork 4 50000
            (.fork 1 3900
              (.leaf 17)
              (.fork 3 50000
                (.fork 3 25000
                  (.fork 4 25000
                    (.fork 0 217500
                      (.leaf 18)
                      (.fork 0 258750
                        (.leaf 19)
                        (.fork 1 5850
                          (.leaf 20)
                          (.fork 1 6825
                            (.leaf 20)
                            (.fork 2 9375
                              (.fork 0 279375
                                (.leaf 19)
                                (.fork 3 12500 (.leaf 19) (.fork 3 18750 (.fork 3 15625 (.leaf 19) (.leaf 0)) (.leaf 0))))
                              (.fork 0 279375
                                (.leaf 21)
                                (.fork 3 12500 (.leaf 21) (.fork 3 18750 (.fork 3 15625 (.leaf 21) (.leaf 0)) (.leaf 0)))))))))
                    (.leaf 22))
                  (.leaf 0))
                (.leaf 0)))
            (.fork 3 50000 (.leaf 23) (.leaf 16))))
        (.fork 4 50000
          (.fork 1 3900
            (.leaf 24)
            (.fork 3 50000
              (.fork 3 25000
                (.fork 2 18750
                  (.fork 0 217500
                    (.leaf 25)
                    (.fork 0 258750
                      (.leaf 26)
                      (.fork 0 279375
                        (.leaf 27)
                        (.fork 1 5850
                          (.leaf 25)
                          (.fork 4 25000 (.fork 3 12500 (.leaf 27) (.fork 3 18750 (.leaf 27) (.leaf 0))) (.leaf 28))))))
                  (.leaf 26))
                (.leaf 0))
              (.leaf 0)))
          (.leaf 29)))
      (.fork 4 50000
        (.fork 2 37500 (.fork 0 217500 (.leaf 30) (.fork 3 50000 (.leaf 25) (.leaf 1))) (.leaf 31))
        (.leaf 32)))
    (.fork 4 50000
      (.fork 2 75000
        (.fork 1 3900 (.leaf 32) (.leaf 33))
        (.fork 4 25000 (.fork 2 87500 (.leaf 32) (.leaf 25)) (.leaf 34)))
      (.leaf 34)))
theorem stemRun : stemTree.run (stemRule.check stemMove) stemBox = true := by
  decide +kernel


def leafRule : Rule := ⟨89000,0,25000,107900,100210,100000,78000,0⟩
def leafBox : Block 6 := ![⟨300000,400100⟩,⟨0,7800⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨100,625⟩]
def leafMove : ℕ → Move := fun i => [
    ⟨0,100000,0,0,0,100000⟩,
    ⟨1000,1000,0,0,0,100000⟩,
    ⟨2000,2000,0,0,0,100000⟩,
    ⟨4000,4000,0,0,0,100000⟩,
    ⟨15000,15000,80000,0,0,0⟩,
    ⟨15000,15000,85000,0,0,0⟩,
    ⟨7500,7500,80000,0,0,0⟩,
    ⟨7500,7500,0,0,0,100000⟩,
    ⟨15000,15000,0,0,0,100000⟩,
    ⟨7500,7500,75000,0,0,0⟩,
    ⟨7500,7500,65000,0,0,0⟩,
    ⟨7500,7500,55000,100000,0,0⟩,
    ⟨37500,37500,80000,0,0,0⟩,
    ⟨25000,25000,0,0,0,100000⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨62500,62500,75000,0,0,0⟩,
    ⟨37500,37500,0,0,0,100000⟩,
    ⟨62500,62500,0,0,0,100000⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,0,0,0,100000⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def leafTree : Tree 6 :=
  (.fork 3 50000
    (.fork 2 50000
      (.fork 2 25000
        (.fork 2 12500
          (.fork 2 6250
            (.fork 2 3125
              (.fork 2 1562
                (.fork 2 781 (.fork 2 390 (.leaf 3) (.leaf 4)) (.fork 2 1171 (.leaf 5) (.leaf 6)))
                (.fork 3 25000
                  (.fork 1 3900
                    (.leaf 7)
                    (.fork 4 50000
                      (.fork 1 5850
                        (.leaf 8)
                        (.fork 4 25000
                          (.fork 1 6825
                            (.leaf 9)
                            (.fork 4 12500
                              (.fork 1 7312
                                (.leaf 10)
                                (.fork 1 7556
                                  (.leaf 10)
                                  (.fork 3 12500
                                    (.fork 2 2343 (.leaf 10) (.fork 3 6250 (.leaf 11) (.leaf 10)))
                                    (.fork 0 350050 (.leaf 10) (.leaf 1)))))
                              (.leaf 12)))
                          (.leaf 13)))
                      (.leaf 14)))
                  (.leaf 6)))
              (.fork 1 3900
                (.leaf 15)
                (.fork 3 25000
                  (.fork 2 4687
                    (.fork 0 350050 (.leaf 11) (.fork 3 12500 (.leaf 11) (.leaf 1)))
                    (.fork 3 12500 (.leaf 16) (.fork 0 350050 (.leaf 17) (.leaf 1))))
                  (.leaf 0))))
            (.fork 2 9375
              (.fork 1 3900 (.leaf 18) (.fork 3 25000 (.fork 2 7812 (.leaf 16) (.leaf 19)) (.leaf 0)))
              (.leaf 19)))
          (.leaf 20))
        (.leaf 21))
      (.leaf 22))
    (.leaf 1))
theorem leafRun : leafTree.run (leafRule.check leafMove) leafBox = true := by
  decide +kernel
end Lamp
end Bits

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Lamp

variable {s m Y b R h U L a z t e u d p q x o i : ℝ}

structure Spot (a z t e : ℝ) : Prop where
  pa : 0 < a
  pz : 0 < z
  uz : z ≤ 0.078
  nt : 0 ≤ t
  ut : t ≤ 1
  uc : t ≤ 1+z-a*z
  max : e+0.24998*a < 1
  product : z*e < 0.0097

def Wins (s m Y b R h U L a z t e u d : ℝ) : Prop :=
  ∃ p q x o i : ℝ, 0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
    0 ≤ o ∧ o ≤ 1 ∧ 0 ≤ i ∧ (L = 0 ∨ 0 < t ∨ 1 ≤ i) ∧
    0 ≤ ticket s m Y b R h U L a z t e u d p q x o i

lemma pct {v : ℕ} (h : v ≤ 100000) : cv v ≤ 1 := (cv_mono h).trans_eq cv_one

lemma Inside_low {x : Fin 6 → ℝ} {B : Block 6} (g : Inside 100000 B x) (j : Fin 6) :
    cv (B j).1 ≤ x j := by
  have h := (g j).1
  norm_num at h
  unfold cv
  linarith

lemma top_choice (lo : 0.01 ≤ t) (hi : t ≤ 1) (pm : 0 ≤ m) (lm : m ≤ 0.46)
    (ps : 0.98 ≤ s) (nz : 0 ≤ z) (uz : z ≤ 0.078) (na : 0 ≤ a) (ua : a ≤ 1.35) :
    let w := a*z*(1-t)
    let D := t+w
    0 < D ∧ 0 ≤ w+m*z*D ∧ w+m*z*D ≤ s*D := by
  intro w D
  have n : 0 ≤ w := mul_nonneg (mul_nonneg na nz) (sub_nonneg.mpr hi)
  have pw : 0 < D := by unfold D; linarith only [n,lo]
  have aw : w ≤ 0.106 := by
    unfold w
    linarith only [mul_le_mul ua uz nz (by norm_num),mul_nonneg (mul_nonneg na nz)
      (by linarith : 0 ≤ t)]
  have m' : m*z ≤ 0.036 := by linarith only [mul_le_mul lm uz nz (by norm_num)]
  refine ⟨pw,add_nonneg n (mul_nonneg (mul_nonneg pm nz) pw.le),?_⟩
  have e : w ≤ 0.94*D := by unfold D; linarith only [lo,aw]
  linarith only [e,mul_le_mul_of_nonneg_right m' pw.le,
    mul_le_mul_of_nonneg_right ps pw.le,pw]

lemma pace_win (w : Spot a z t e) (ua : a ≤ 1.35) (pm : 0 ≤ m) (lm : m ≤ 0.46)
    (lo : 0.01 ≤ t) (ps : 0.98 ≤ s) (av : 0 ≤ pace s m 0 R h U L a z t e d) :
    Wins s m 0 1 R h U L a z t e u d := by
  obtain ⟨pD,px,ux⟩ := top_choice lo w.ut pm lm ps w.pz.le w.uz w.pa.le ua
  let W := a*z*(1-t)
  let D := t+W
  let X := W+m*z*D
  let x := X/(s*D)
  have pos : 0 < s*D := mul_pos (by linarith) pD
  have hx : x * (s*D) = X := div_mul_cancel₀ _ pos.ne'
  refine ⟨1,1,x,0,0,zero_le_one,le_rfl,one_pos,le_rfl,div_nonneg px pos.le,
      (div_le_one pos).mpr ux,le_rfl,zero_le_one,le_rfl,.inr (.inl (by linarith)),?_⟩
  apply nonneg_of_mul_nonneg_left _ pos
  apply le_trans av
  apply le_of_eq
  have eq : den 0 1 a z t 1 = D := by simp [den,D,W]
  unfold pace ticket
  dsimp only
  rw [eq]
  change (1+z)*(s*D*(D*(amount s m 0 L a z d+e*(1+m*z))-a*W-e*(a*z))+
    a*X*(2*value h a z t d*(s*D)-R*X))-e*s*D*(s*D*(1+U*(1-a)*z)+a*z*X) = _
  rw [← hx]
  unfold X at hx
  unfold W at hx ⊢
  linear_combination (1+z)*s*D*a*u*hx

def Certifies (r : Rule) (u : Fin 6 → ℝ) :=
    Spot (u 0) (u 1) (u 2) (u 3) →
    (cv r.B = 1 → u 0 ≤ 1.35) →
    Wins (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U)
      (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)

theorem Rule.verify (r : Rule) (pick : ℕ → Move) (u : Fin 6 → ℝ) (B : Block 6) (i : ℕ)
    (hx : Inside 100000 B u) (ok : r.check pick B i = true) : Certifies r u := by
  intro w st
  match i with
  | 0 =>
    have m : 97000000 ≤ (B 1).1*(B 3).1 := of_decide_eq_true ok
    have m' : (97000000:ℝ) ≤ ↑(B 1).1 * ↑(B 3).1 := by exact_mod_cast m
    have b := mul_le_mul (Inside_low hx 1) (Inside_low hx 3) (cv_n _) w.pz.le
    unfold cv at b
    linarith only [b,m',w.product]
  | 1 =>
    have m : 10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1 := of_decide_eq_true ok
    have m' : (10000000000:ℝ) ≤ 100000 * ↑(B 3).1 + 24998 * ↑(B 0).1 := by exact_mod_cast m
    have a := Inside_low hx 0
    have e := Inside_low hx 3
    unfold cv at a e
    linarith only [a,e,m',w.max]
  | 2 =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨y,b,t,s,m⟩,l⟩ := ok
    have uB : cv r.B = 1 := by rw [b,cv_one]
    have nY : cv r.Y = 0 := by rw [y]; norm_num [cv]
    have a := r.dynamic_ok _ _ hx l
    rw [nY] at a
    rw [nY,uB]
    apply pace_win w (st uB) (cv_n _) _ _ _ a
    · exact (cv_mono m).trans (by norm_num [cv])
    · exact le_trans (by norm_num [cv]) ((cv_mono t).trans (Inside_low hx 2))
    · exact le_trans (by norm_num [cv]) (cv_mono s)
  | j+3 =>
    simp only [check,Move.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨q,g,v,o,x,k,l⟩,e⟩ := ok
    have qp : 0 < cv (pick j).Q := by unfold cv; positivity
    have mx : cv (pick j).X + cv (pick j).F ≤ 1 := by
      have b := pct x
      unfold cv at *
      rw [Nat.cast_add,add_mul] at b
      exact b
    refine ⟨_,_,_,_,_,cv_n _,cv_mono g,qp,pct v,?_,?_,cv_n _,pct o,cv_n _,?_,
      r.static_ok (pick j) _ _ hx e⟩
    · exact add_nonneg (cv_n _) (mul_nonneg (cv_n _) (sub_nonneg.mpr w.uc))
    · rcases k with h|h
      · rw [h]
        norm_num [cv] at mx ⊢
        linarith only [mx,show (0:ℝ) ≤ ↑(pick j).F by positivity]
      · have a := cv_one.ge.trans ((cv_mono h).trans (Inside_low hx 0))
        have u' : 1+u 1-u 0*u 1-u 2 ≤ 1 := by
          linarith only [w.nt,mul_le_mul_of_nonneg_right a w.pz.le]
        exact le_trans (add_le_add le_rfl (mul_le_of_le_one_right (cv_n _) u')) mx
    · rcases l with h|h|h
      · left; rw [h]; norm_num [cv]
      · exact .inr (.inl (lt_of_lt_of_le
          (by unfold cv; positivity) (Inside_low hx 2)))
      · exact .inr (.inr (cv_one.ge.trans (cv_mono h)))

def Gives (a z d s m Y b R h U L : ℝ) :=
   ∀ t e u, Spot a z t e → 0 ≤ e → 0 ≤ u → u ≤ 1 → Wins s m Y b R h U L a z t e u d

lemma to_cube {lo hi : ℕ} (w : Spot a z t e) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (ld : 0.001 ≤ d) (ud : d ≤ 0.00625) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,7800),(0,100000),(0,100000),(0,100000),(100,625)]
      ![a,z,t,e,u,d] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,w.uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud]

lemma use_run {r : Rule} {pick : ℕ → Move} {T : Tree 6} {lo hi : ℕ}
    (run : T.run (r.check pick)
      ![(lo,hi),(0,7800),(0,100000),(0,100000),(0,100000),(100,625)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (ld : 0.001 ≤ d) (ud : d ≤ 0.00625)
    (step : cv r.B = 1 → a ≤ 1.35) :
    Gives a z d (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U) (cv r.L) := by
  intro t e u w ne nu uu
  exact Tree.good (r.verify pick) T (to_cube w ne nu uu ld ud a0 a1) run w step

lemma budGives (z : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (ld : 0.001 ≤ d) (ud : d ≤ 0.00625) :
    Gives a z d 1 0.46 0 1 1.001 0 1 1 := by
  have k := use_run (lo:=0) (hi:=100000) (a:=a) (z:=z) (r:=budRule)
    (pick:=budMove) (T:=budTree) budRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,budRule]; linarith)
  norm_num [cv,budRule] at k ⊢
  exact k

lemma seedGives (z : ℝ) (a0 : 1 ≤ a) (a1 : a ≤ 1.35) (ld : 0.001 ≤ d) (ud : d ≤ 0.00625) :
    Gives a z d 0.98 0.46 0 1 1.001 1 0.78 1 := by
  have k := use_run (lo:=100000) (hi:=135000) (a:=a) (z:=z) (r:=seedRule)
    (pick:=seedMove) (T:=seedTree) seedRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,seedRule]; linarith)
  norm_num [cv,seedRule] at k ⊢
  exact k

lemma stemGives (z : ℝ) (a0 : 1.35 ≤ a) (a1 : a ≤ 3) (ld : 0.001 ≤ d) (ud : d ≤ 0.00625) :
    Gives a z d 0.88 2 0 1.079 1.0021 1 0.78 0 := by
  have k := use_run (lo:=135000) (hi:=300000) (a:=a) (z:=z) (r:=stemRule)
    (pick:=stemMove) (T:=stemTree) stemRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,stemRule])
  norm_num [cv,stemRule] at k ⊢
  exact k

lemma leafGives (z : ℝ) (a0 : 3 ≤ a) (a1 : a ≤ 4.001) (ld : 0.001 ≤ d) (ud : d ≤ 0.00625) :
    Gives a z d 0.89 0 0.25 1.079 1.0021 1 0.78 0 := by
  have k := use_run (lo:=300000) (hi:=400100) (a:=a) (z:=z) (r:=leafRule)
    (pick:=leafMove) (T:=leafTree) leafRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,leafRule])
  norm_num [cv,leafRule] at k ⊢
  exact k

noncomputable def blend (b Y p q k t u o : ℝ) :=
  p*(q*k*(b-t)/((1+2*Y)*b*t+q*k*(b-t)))*(1-u)+(1-p)*bar o u

noncomputable def share (b Y p q k t : ℝ) :=
  p*(1+2*Y)*k*b/((1+2*Y)*b*t+q*k*(b-t))

noncomputable def toll (s m Y U a z x : ℝ) :=
  s*(1+U*(1-a)*z+a*z*x)/(1+z) - (1+2*Y) - m*z

lemma den_pos (ba : 1 ≤ b) (ny : 0 ≤ Y) (na : 0 < a) (nz : 0 < z)
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q) : 0 < den Y b a z t q := by
  have pb : 0 < b := lt_of_lt_of_le zero_lt_one ba
  have h : 0 ≤ b-t := sub_nonneg.mpr (ut.trans ba)
  unfold den
  rcases nt.eq_or_lt with e|e
  · subst t; simp; positivity
  positivity

lemma charge (ba : 1 ≤ b) (ny : 0 ≤ Y) (na : 0 < a) (nz : 0 < z)
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q)
    (ok : 0 ≤ ticket s m Y b R h U L a z t e u d p q x o i) :
    a*(blend b Y p q (a*z) t u o + (a*z)*(a*z)*i + (s*x-Y-m*z)*u -
      s*x*(2*value h a z t d - R*x)) +
      e*(toll s m Y U a z x+share b Y p q (a*z) t) ≤ amount s m Y L a z d := by
  have pd := den_pos ba ny na nz nt ut pq
  unfold ticket at ok
  dsimp only at ok
  unfold blend toll share
  change 0 < (1+2*Y)*b*t+q*(a*z)*(b-t) at pd
  unfold den at ok
  generalize (1+2*Y)*b*t+q*(a*z)*(b-t) = D at ok pd ⊢
  field_simp
  linarith only [ok]

end Lamp
end Bits

/- Scalar bounds for a single weighted reduction. -/

namespace Packet617
namespace Bright
open Finset Bits.Lamp Infer
open scoped Classical
noncomputable section

variable {δ z γ ν β c k e P B F J u h f r t b s m Y R U L a d w v p q x o i κ : ℝ}

lemma denom_pos (pb : 1 ≤ b) (nt : 0 ≤ t) (ut : t ≤ 1) (p : 0 < κ) :
    0 < denom b κ t := by
  have nn : 0 ≤ 1-t/b := sub_nonneg.mpr ((div_le_one (by linarith : 0 < b)).mpr (ut.trans pb))
  unfold denom
  rcases nt.eq_or_lt with y|y
  · rw [← y]; simpa
  positivity

lemma fraction_error {b' : ℝ} (pb : 1 ≤ b) (ub : b ≤ b')
    (nt : 0 ≤ t) (low : t*b' = f*b+t*L) (nl : 0 ≤ L) :
    0 ≤ t/b-f/b' ∧ t/b-f/b' ≤ t*L := by
  have p : 0 < b := by linarith
  have q := p.trans_le ub
  have one : 1 ≤ b*b' := one_le_mul_of_one_le_of_one_le pb (pb.trans ub)
  have eq : t/b-f/b'=t*L/(b*b') := by field_simp; linarith only [low]
  rw [eq]
  exact ⟨by positivity,div_le_self (by positivity) one⟩

lemma ratio {b' : ℝ} (pb : 1 ≤ b) (ub : b ≤ b') (nt : 0 ≤ t) (ut : t ≤ 1)
    (tf : t ≤ f) (low : t*b' = f*b+t*L) (nl : 0 ≤ L)
    (nw : 0 ≤ w) (uw : w ≤ 1) (pk : 0 < κ) (kc : κ ≤ k)
    (nb : 0 ≤ B) (pay : denom b' κ f*r ≤ κ*(1-f/b')*w+B) :
    r ≤ (κ*(1-t/b)*w+B)/denom b κ t + k*L := by
  obtain ⟨a,y⟩ := fraction_error pb ub nt low nl
  let D := denom b κ t
  let D' := denom b' κ f
  have p : 0 < D := denom_pos pb nt ut pk
  have v : 0 ≤ 1-t/b := sub_nonneg.mpr ((div_le_one (by linarith : 0 < b)).mpr (ut.trans pb))
  have l : t ≤ D := le_add_of_nonneg_right (mul_nonneg pk.le v)
  have d : D ≤ D' := by
    unfold D D' denom
    linarith only [tf,mul_nonneg pk.le a]
  have ax : t*(1-f/b') - f*(1-t/b) ≤ t*t*L := by
    linarith only [mul_le_mul_of_nonneg_left y nt,
      mul_le_mul_of_nonneg_right tf v]
  have wx : (t*(1-f/b')-f*(1-t/b))*w ≤ t*t*L :=
    le_trans (mul_le_mul_of_nonneg_right ax nw) (mul_le_of_le_one_right (by positivity) uw)
  have kx := mul_le_mul_of_nonneg_left wx pk.le
  have fine : κ*(t*t*L) ≤ D*D'*(k*L) := by
    have pd : 0 < D' := p.trans_le d
    calc
      _ = t*t*(κ*L) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul l (l.trans d) nt p.le)
        (mul_le_mul_of_nonneg_right kc nl) (mul_nonneg pk.le nl) (by positivity)
  rw [← sub_le_iff_le_add,le_div_iff₀ p]
  apply le_of_mul_le_mul_left _ (p.trans_le d)
  have h : D*(κ*(1-f/b')*w)-D'*(κ*(1-t/b)*w) =
      κ*((t*(1-f/b')-f*(1-t/b))*w) := by unfold D D' denom; ring
  change D'*r ≤ _ at pay
  linarith only [mul_le_mul_of_nonneg_left pay p.le, mul_le_mul_of_nonneg_right d nb,
    h,kx,fine]

lemma point_bounds (h₀ : Point δ z γ 0 0 c k e P B F J u h f r) :
    r ≤ 1-γ*u ∧ r ≤ 0.75001-γ*u/2 := by
  simpa using And.intro h₀.cap h₀.large

lemma priced (h₀ : Point δ z γ 0 0 c k e P B F J u h f r)
    (no : 0 ≤ o) (uo : o ≤ 1) :
    r+(γ*u-min 1 (γ*u)) ≤ bar o (min 1 (γ*u)) := by
  obtain ⟨a,b⟩ := point_bounds h₀
  unfold bar
  rcases le_total 1 (γ*u) with e|e
  · rw [min_eq_left e]
    linarith only [a,uo]
  · rw [min_eq_right e]
    linarith only [mul_le_mul_of_nonneg_left a no,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr uo)]

lemma centered (h₀ : Point δ z γ 0 0 c k e P B F J u h f r)
    (nu : 0 ≤ γ*u) (nb : 0 ≤ B) (np : 0 ≤ P)
    (pb : 1 ≤ b) (ub : c ≤ max 1 c*b+L)
    (ul : 1-δ+F ≤ max 1 c*b+L) (nl : 0 ≤ L)
    (nt : 0 ≤ t) (ut : t ≤ 1) (eq : f = max 1 c*t)
    (pk : 0 < κ) (kc : κ ≤ k) (uk : k ≤ 1) :
    r+(γ*u-min 1 (γ*u)) ≤ P/κ +
      (κ*(1-t/b)*(1-min 1 (γ*u))+B)/denom b κ t + k*L := by
  have kb := pk.trans_le kc
  have v : 0 ≤ 1-t/b := sub_nonneg.mpr ((div_le_one (by linarith : 0 < b)).mpr (ut.trans pb))
  have dp := denom_pos pb nt ut pk
  have w : b ≤ max 1 c*b+L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_left (by linarith) (le_max_left ..)) nl
  rcases le_total 1 (γ*u) with e|e
  · rw [min_eq_left e,sub_self,mul_zero,zero_add]
    apply le_trans (b:=0)
    · linarith only [(point_bounds h₀).1]
    positivity
  rw [min_eq_right e,sub_self,add_zero]
  have p := h₀.test _ _ pk (kc.trans (uk.trans (pb.trans w))) ub ul
  simp only [zero_mul,add_zero] at p
  have g := ratio pb w nt ut
    (show t ≤ f by rw [eq]; exact le_mul_of_one_le_left nt (le_max_left ..))
    (by rw [eq]; ring) nl (sub_nonneg.mpr e) (sub_le_self 1 nu) pk kc nb p
  linarith only [g]

lemma piece {w : ℝ} (pb : 1 ≤ b) (nt : 0 ≤ t) (ut : t ≤ 1)
    (pk : 0 < k) (ny : 0 ≤ Y) (pq : 0 < q) (eq : κ=q*k/(1+2*Y)) :
    k*(p*((κ*(1-t/b)*(1-w)+B)/denom b κ t)+(1-p)*bar o w) =
      k*blend b Y p q k t w o+B*share b Y p q k t := by
  have pn : 0 < 1+2*Y := by positivity
  have b0 : 0 < b := by linarith
  have pκ := eq.symm ▸ (by positivity : 0 < q*k/(1+2*Y))
  have dp := denom_pos pb nt ut (show 0 < κ from pκ)
  have v : (1+2*Y)*b*t+q*k*(b-t) = (1+2*Y)*b*denom b κ t := by
    unfold denom
    rw [eq]
    field_simp
  unfold blend share
  rw [v]
  generalize denom b κ t = y at dp ⊢
  rw [eq]
  field_simp
  ring

lemma mixed (h₀ : Point δ z γ 0 0 c k e P B F J u h f r)
    (nu : 0 ≤ γ*u) (nb : 0 ≤ B) (np : 0 ≤ P)
    (pb : 1 ≤ b) (ub : c ≤ max 1 c*b+L)
    (ul : 1-δ+F ≤ max 1 c*b+L) (nl : 0 ≤ L)
    (nt : 0 ≤ t) (ut : t ≤ 1) (eq : f = max 1 c*t)
    (pk : 0 < k) (uk : k ≤ 1) (ny : 0 ≤ Y)
    (lp : 0 ≤ p) (up : p ≤ q) (pq : 0 < q) (uq : q ≤ 1)
    (no : 0 ≤ o) (uo : o ≤ 1) :
    k*(r+(γ*u-min 1 (γ*u))) ≤
      k*blend b Y p q k t (min 1 (γ*u)) o + B*share b Y p q k t +
      (1+2*Y)*P+k^2*L := by
  let N := 1+2*Y
  let A := q*k/N
  have pn : 0 < N := by unfold N; positivity
  have pa : 0 < A := by unfold A; positivity
  have ua : A ≤ k := by
    unfold A
    rw [div_le_iff₀ pn]
    unfold N
    linarith only [mul_le_mul_of_nonneg_right uq pk.le,mul_nonneg pk.le ny]
  have h1 := centered h₀ nu nb np pb ub ul nl nt ut eq pa ua uk
  have h2 := priced h₀ no uo
  have h3 := piece (o:=o) (w:=min 1 (γ*u)) (p:=p) (B:=B) (κ:=A) pb nt ut pk ny pq rfl
  have h4 : k*p*(P/A) ≤ (1+2*Y)*P := by
    unfold A N
    field_simp
    linarith only [mul_le_mul_of_nonneg_right up np]
  linarith only [h3,h4,mul_le_mul_of_nonneg_left h1 (mul_nonneg pk.le lp),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg pk.le (sub_nonneg.mpr (up.trans uq))),
    mul_le_mul_of_nonneg_right (up.trans uq) (mul_nonneg (sq_nonneg k) nl)]

def coarse (s m Y R U L a z t k f B r w x : ℝ) :=
  k*(r + (s*x-Y-m*z)*w - s*x*(2*t-R*x)+k*k*(L*Plan.exact0 f)) +
    B*toll s m Y U a z x

lemma pzero (_nl : 0 ≤ L) (ul : L ≤ 1) (ni : 0 ≤ i)
    (eq : f = max 1 c*t) (h : L = 0 ∨ 0 < t ∨ 1 ≤ i) :
    L*Plan.exact0 f ≤ i := by
  by_cases m : f=0
  · rw [Plan.exact0,ite_eq_left m,mul_one]
    rcases h with e|p|s
    · exact e.le.trans ni
    · have : 0 < max 1 c*t := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) p
      linarith
    · exact ul.trans s
  simpa [Plan.exact0,m] using ni

lemma coarse_cost {H : ℝ}
    (h₀ : Point δ z γ 0 0 c k e P B F J u h f r) (nu : 0 ≤ γ*u)
    (nb : 0 ≤ B) (np : 0 ≤ P) (pk : 0 < k) (uk : k ≤ 1)
    (nl : 0 ≤ L) (ul : L ≤ 1) (nf : 0 ≤ F)
    (pb : 1 ≤ b) (ub : c ≤ max 1 c*b+L*F)
    (uf : 1-δ+F ≤ max 1 c*b+L*F)
    (ns : 0 ≤ s) (us : s ≤ 1) (ny : 0 ≤ Y) (nm : 0 ≤ m)
    (spot : Spot a z t (B/z)) (eq : f = max 1 c*t) (ak : a*z = k)
    (win : Wins s m Y b R H U L a z t (B/z) (min 1 (γ*u)) δ) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧
      coarse s m Y R U L a z (value H a z t δ) k f B r (γ*u) x ≤
        z*amount s m Y L a z δ + (1+2*Y)*P + k^2*(L*F) := by
  obtain ⟨p,q,x,o,i,lp,up,pq,uq,nx,ux,no,uo,ni,ci,g⟩ := win
  refine ⟨x,nx,ux,?_⟩
  have bill := charge pb ny spot.pa spot.pz spot.nt spot.ut pq g
  rw [ak] at bill
  have zb := mul_le_mul_of_nonneg_left bill spot.pz.le
  rw [mul_add z,← mul_assoc z (B/z),show ∀ A : ℝ, z*(a*A)= k*A by
      intro A; rw [← mul_assoc,mul_comm z,ak],mul_div_cancel₀ _ spot.pz.ne'] at zb
  have bound := mixed h₀ nu nb np pb ub uf (mul_nonneg nl nf) spot.nt spot.ut eq
    pk uk ny lp up pq uq no uo
  have iz := pzero nl ul ni eq ci
  have ls : s*x-Y-m*z ≤ 1 := by
    linarith only [mul_le_of_le_one_right ns ux,us,ny,mul_nonneg nm spot.pz.le]
  have c1 := mul_le_mul_of_nonneg_right ls
    (mul_nonneg pk.le (sub_nonneg.mpr (min_le_right 1 (γ*u))))
  have c2 := mul_le_mul_of_nonneg_left iz (pow_nonneg pk.le 3)
  unfold coarse
  linarith only [zb,bound,c1,c2]

open Strong Sample
variable {T E H W : ℝ}

def terms (s m Y L k z δ γ : ℝ) : Rates :=
  { S := s/(1-δ), L := m*z*γ, Y := Y, V := L*k^2 }

def loss (δ z T γ : ℝ) :=
  z*(0.35*z*z+1.25*δ*z+0.009*δ+0.46*γ*T)

lemma compare (sd : δ < 1)
    (ns : 0 ≤ s) (nk : 0 ≤ k) (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (m1 : (1-δ)*t ≤ (1-δ)*c-f)
    (m2 : 1-δ+δ*k ≤ (1-δ)*R)
    (m3 : δ*(2*(c+k)+T) ≤ (1-δ)*γ)
    (m4 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*((1+U*(1-a)*z+a*z*x)/(1+z))) :
    let pay := terms s m Y L k z δ γ
    k*(r-bill pay δ γ c k T E u h f x 0 0 0) +
      priceCap pay δ z γ c k T E P (γ*E) J F H ≤
    coarse s m Y R U L a z t k f (γ*E) r (γ*u) x+
      (s*c*(1-c)+m*z*γ*T+(1+2*Y)*(γ*E)+2*Y*(z-0.24999*k-P-γ*E)-L*k^2*F) := by
  intro pay
  have j : 0 < 1-δ := sub_pos.mpr sd
  apply le_of_mul_le_mul_left _ j
  have a1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg (mul_nonneg ns nk) nx)
  have a2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (mul_nonneg ns nk) (sq_nonneg x))
  have a3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg (mul_nonneg (mul_nonneg ns nk) nx) nu)
  have a4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg ns ne)
  have eq : s*(1+U*(1-a)*z+a*z*x)/(1+z) = s*((1+U*(1-a)*z+a*z*x)/(1+z)) := by ring
  unfold coarse toll
  rw [eq]
  simp only [bill,priceCap,pay,terms,sqFee,zero_mul,add_zero]
  have k1 : (1-δ)*(s/(1-δ)) = s := mul_div_cancel₀ _ j.ne'
  generalize s/(1-δ) = X at k1 ⊢
  generalize (1+U*(1-a)*z+a*z*x)/(1+z) = Y' at a4 ⊢
  rw [← k1] at a1 a2 a3 a4 ⊢
  linarith only [a1,a2,a3,a4]

lemma cash_out (pz : 0 < z) (edge : c+k=1+z) (ak : a*z=k)
    (pay : γ*T < 0.0097) (nm : 0 ≤ m)
    (md : (L = 1 ∧ m = 0.46) ∨ L = 0) :
    z*amount s m Y L a z δ + (1+2*Y)*P + k^2*(L*F)+
      (s*c*(1-c)+m*z*γ*T+(1+2*Y)*(γ*E)+2*Y*(z-0.24999*k-P-γ*E)-L*k^2*F) ≤
      L * loss δ z T γ + (k-z)+P+γ*E := by
  unfold amount loss
  rw [show c = 1+z-a*z by linarith only [edge,ak],← ak]
  rcases md with ⟨l,m'⟩|l
  · rw [l,m']; exact le_of_eq (by ring)
  rw [l]
  linarith only [mul_le_mul_of_nonneg_left pay.le (mul_nonneg nm pz.le)]

def ask (δ z T : ℝ) := δ*(2+T)*(1+z)/(1-δ)

/-- Data about the whole neighbourhood used in each scalar estimate. -/
structure Frame (δ z γ c k a T E P F : ℝ) : Prop where
  ld : 0.001 ≤ δ
  ud : δ ≤ 0.00625
  pz : 0 < z
  uz : z ≤ 0.078
  edge : c+k=1+z
  pk : 0 < k
  ak : a*z=k
  nt : 0 ≤ T
  ut : T ≤ 0.556
  price : γ = ask δ z T
  ne : 0 ≤ E
  et : E ≤ T
  np : 0 ≤ P
  nf : 0 ≤ F
  deal : 1-δ+F ≤ 1.079
  budget : γ*E+0.24999*k < z

namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g

lemma pa : 0 < a := pos_of_mul_pos_left (g.ak.symm ▸ g.pk) g.pz.le
lemma pd : 0 < δ := by linarith only [g.ld]
lemma sd : δ < 1 := by linarith only [g.ud]
lemma den : 0 < 1-δ := sub_pos.mpr g.sd
lemma pg : 0 < γ := by
  rw [g.price,ask]
  have := g.pd
  have := g.pz
  have := g.nt
  exact div_pos (by positivity) g.den
lemma ua : a ≤ 4.001 := by
  have m := mul_nonneg g.pg.le g.ne
  apply le_of_mul_le_mul_right _ g.pz
  linarith only [g.ak,g.budget,m,g.pz]
lemma uk : k ≤ 0.313 := by
  rw [← g.ak]
  linarith only [mul_le_mul g.ua g.uz g.pz.le (by norm_num)]
lemma ultra : γ*(1-δ) = δ*(2+T)*(1+z) := by
  rw [g.price,ask,div_mul_cancel₀ _ g.den.ne']
lemma pay : γ*T < 0.0097 := by
  apply lt_of_mul_lt_mul_right _ g.den.le
  have p := g.pd
  have t := g.nt
  have pz := g.pz
  calc
    γ*T*(1-δ) = δ*(2+T)*(1+z)*T := by rw [← g.ultra]; ring
    _ ≤ 0.00625*(2+0.556)*(1+0.078)*0.556 := by
      gcongr
      all_goals first | exact g.ud | exact g.uz | exact g.ut
    _ < _ := by linarith only [g.ud]
lemma len : δ*(2*(c+k)+T) ≤ (1-δ)*γ := by
  rw [g.edge,mul_comm _ γ,g.ultra]
  linarith only [mul_nonneg (mul_nonneg g.pd.le g.nt) g.pz.le]


lemma allowance (nx : 0 ≤ x)
    (hh : (a ≤ 1 ∧ U = 1) ∨ (1 ≤ a ∧ U = 0.78)) :
    δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*((1+U*(1-a)*z+a*z*x)/(1+z)) := by
  have e : 0 ≤ ((2+T)*U-2)*((1-a)*z) := by
    rcases hh with ⟨aa,uu⟩|⟨aa,uu⟩ <;> rw [uu]
    · exact mul_nonneg (by linarith only [g.nt]) (mul_nonneg (sub_nonneg.mpr aa) g.pz.le)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [g.ut])
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr aa) g.pz.le)
  rw [mul_comm _ γ,g.ultra,mul_assoc (_*(2+T)),mul_div_cancel₀ _ (by linarith only [g.pz] : 1+z≠0),
    g.ak,mul_assoc δ]
  apply mul_le_mul_of_nonneg_left _ g.pd.le
  linarith only [e,g.edge,g.ak,mul_nonneg (mul_nonneg g.nt g.pk.le) nx]

lemma slope (rr : (a ≤ 1.35 ∧ R = 1.001) ∨ R = 1.0021) : 1-δ+δ*k ≤ (1-δ)*R := by
  rcases rr with ⟨a',rfl⟩|rfl
  · have q : k ≤ 0.106 := by linarith only [g.ak,mul_le_mul a' g.uz g.pz.le (by norm_num)]
    linarith only [g.ud,mul_le_mul g.ud q g.pk.le (by norm_num)]
  linarith only [g.ud,mul_le_mul g.ud g.uk g.pk.le (by norm_num)]

lemma norm (nt : 0 ≤ t) (ut : t ≤ 1) (eq : f=max 1 c*t)
    (hh : (a ≤ 1 ∧ h = 0) ∨ (1 ≤ a ∧ h = 1)) :
    (1-δ)*value h a z t δ ≤ (1-δ)*c-f := by
  have cap : max 1 c ≤ 1.078 :=
    max_le (by norm_num) (by linarith only [g.edge,g.pk,g.uz])
  have p : δ*(max 1 c) ≤ (1-δ)*(1.09*δ) := by
    linarith only [mul_le_mul_of_nonneg_left cap g.pd.le,mul_le_mul_of_nonneg_left g.ud g.pd.le,g.pd]
  have a' : (1-δ)*((1+1.09*δ)*t) ≥ max 1 c*t-(1-δ)*((max 1 c-1)*t) := by
    linarith only [mul_le_mul_of_nonneg_right p nt]
  rw [eq]
  unfold value
  rcases hh with ⟨aa,rfl⟩|⟨aa,rfl⟩
  · have c1 : 1 ≤ c := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
    rw [max_eq_right c1] at a' ⊢
    linarith only [a',mul_nonneg g.den.le (mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr ut))]
  · have c1 : c ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
    rw [max_eq_left c1] at a' ⊢
    linarith only [a',congrArg ((1-δ)*·) g.edge,congrArg ((1-δ)*·) g.ak]

lemma make_spot (ff : 0 ≤ f) (uf : f ≤ c) :
    ∃ t, f=max 1 c*t ∧ Spot a z t (γ*E/z) := by
  have m : 1 ≤ max 1 c := le_max_left ..
  have p : 0 < max 1 c := lt_of_lt_of_le zero_lt_one m
  refine ⟨f/(max 1 c),(mul_div_cancel₀ _ p.ne').symm,
    g.pa,g.pz,g.uz,div_nonneg ff p.le,(div_le_one p).mpr (uf.trans (le_max_right ..)),?_,?_,?_⟩
  · exact (div_le_self ff m).trans (by linarith only [uf,g.edge,g.ak])
  · apply lt_of_mul_lt_mul_right _ g.pz.le
    rw [add_mul,div_mul_cancel₀ _ g.pz.ne']
    linarith only [g.budget,g.ak,g.pk]
  · rw [mul_div_cancel₀ _ g.pz.ne']
    exact (mul_le_mul_of_nonneg_left g.et g.pg.le).trans_lt g.pay

lemma claim (G : Gives a z δ s m Y b R W U L)
    (ns : 0 ≤ s) (us : s ≤ 1) (nm : 0 ≤ m) (ny : 0 ≤ Y)
    (hu : (a ≤ 1 ∧ W = 0 ∧ U = 1) ∨ (1 ≤ a ∧ W = 1 ∧ U = 0.78))
    (hb : (a ≤ 1.35 ∧ R = 1.001 ∧ L = 1 ∧ m = 0.46 ∧ b = 1) ∨
      (R = 1.0021 ∧ L = 0 ∧ b = 1.079)) :
    Claim (terms s m Y L k z δ γ) δ z γ 0 0 c k e T E P (γ*E) J F H (L*loss δ z T γ) := by
  have nl : 0 ≤ L := by rcases hb with ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩ <;> norm_num
  have ul : L ≤ 1 := by rcases hb with ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩ <;> norm_num
  constructor
  · exact ⟨div_nonneg ns g.den.le,le_rfl,le_rfl,le_rfl,
      mul_nonneg (mul_nonneg nm g.pz.le) g.pg.le,le_rfl,ny,mul_nonneg nl (sq_nonneg _)⟩
  intro u h f r P₁
  obtain ⟨t,eq,spot⟩ := g.make_spot P₁.zero P₁.full
  have nu := mul_nonneg g.pg.le P₁.length
  have nb := mul_nonneg g.pg.le g.ne
  have win := G t _ _ spot (div_nonneg nb g.pz.le) (le_min zero_le_one nu) (min_le_left ..)
  have pb : 1 ≤ b := by rcases hb with ⟨_,_,_,_,rfl⟩|⟨_,_,rfl⟩ <;> norm_num
  have p1 : 1 ≤ max 1 c := le_max_left ..
  have b1 : max 1 c ≤ max 1 c*b+L*F :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (zero_le_one.trans p1) pb) (mul_nonneg nl g.nf)
  have uf : 1-δ+F ≤ max 1 c*b+L*F := by
    rcases hb with ⟨_,_,l,_,d⟩|⟨_,l,d⟩ <;> rw [l,d]
    · linarith only [g.pd,p1]
    linarith only [g.deal,p1]
  obtain ⟨x,nx,ux,cost⟩ := coarse_cost P₁ nu nb g.np g.pk (by linarith only [g.uk]) nl ul
    g.nf pb ((le_max_right ..).trans b1) uf ns us ny nm spot eq g.ak win
  refine ⟨x,0,0,0,nx,ux,le_rfl,zero_le_one,by simp [terms],by simp [terms],?_⟩
  refine (compare g.sd ns g.pk.le nx P₁.length g.ne
    (g.norm (h:=W) spot.nt spot.ut eq (by tauto)) (g.slope (R:=R) (by tauto)) g.len
      (g.allowance (U:=U) nx (by tauto))).trans ?_
  exact (add_le_add_left cost _).trans (cash_out (E:=E) g.pz g.edge g.ak g.pay nm (by tauto))


theorem low (aa : a ≤ 1.35) :
    ∃ rates, Claim rates δ z γ 0 0 c k e T E P (γ*E) J F H (loss δ z T γ) := by
  rcases le_total a 1 with i|i
  · refine ⟨terms 1 0.46 0 1 k z δ γ,?_⟩
    simpa only [one_mul] using g.claim (e:=e) (J:=J) (H:=H)
      (budGives z g.pa.le i g.ld g.ud) (by norm_num) le_rfl (by norm_num) le_rfl
      (.inl ⟨i,rfl,rfl⟩) (.inl ⟨aa,rfl,rfl,rfl,rfl⟩)
  refine ⟨terms 0.98 0.46 0 1 k z δ γ,?_⟩
  simpa only [one_mul] using g.claim (e:=e) (J:=J) (H:=H)
    (seedGives z i aa g.ld g.ud) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (.inr ⟨i,rfl,rfl⟩) (.inl ⟨aa,rfl,rfl,rfl,rfl⟩)

theorem high (aa : 1.35 ≤ a) :
    ∃ rates, Claim rates δ z γ 0 0 c k e T E P (γ*E) J F H 0 := by
  have h : 1 ≤ a := by linarith only [aa]
  rcases le_total a 3 with i|i
  · refine ⟨terms 0.88 2 0 0 k z δ γ,?_⟩
    simpa only [zero_mul] using g.claim (e:=e) (J:=J) (H:=H)
      (stemGives z aa i g.ld g.ud) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (.inr ⟨h,rfl,rfl⟩) (.inr ⟨rfl,rfl,rfl⟩)
  refine ⟨terms 0.89 0 0.25 0 k z δ γ,?_⟩
  simpa only [zero_mul] using g.claim (e:=e) (J:=J) (H:=H)
    (leafGives z i g.ua g.ld g.ud) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (.inr ⟨h,rfl,rfl⟩) (.inr ⟨rfl,rfl,rfl⟩)

end Frame

end
end Bright
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Climb
open Arcs Track Soft Infer Bright Strong
variable {z γ c d e T J H P K Q k : ℝ}

lemma rest_le (u : Cut Y t) (p : Positive Y w) :
    (∑ i ∈ Y\part Y t, w i) ≤ ∑ i ∈ tail Y t,rem w t i := by
  have j := u.rest w (fun _ => 1)
  simp only [mul_one] at j
  rw [j]
  exact le_add_of_nonneg_right (sum_nonneg fun i hi =>
    mul_nonneg (p.nn i (part_sub _ _ hi)) (sub_nonneg.mpr (u.ub i)))

lemma var_nn (u : Cut Y t) (p : Positive Y w) :
    0 ≤ variance Y w t := sum_nonneg fun i hi =>
  mul_nonneg (mul_nonneg (p.nn i (part_sub _ _ hi)) (u.nn i)) (sub_nonneg.mpr (u.ub i))

lemma high_price (nd : 0 ≤ δ) (ud : δ < 1) (nt : 0 ≤ T) (nz : 0 ≤ z) :
    δ*(2+T) ≤ (1-δ)*ask δ z T := by
  rw [ask,mul_div_cancel₀ _ (sub_pos.mpr ud).ne']
  linarith only [mul_nonneg (mul_nonneg nd (by linarith : 0 ≤ 2+T)) nz]

lemma nask (nd : 0 ≤ δ) (ud : δ < 1) (nt : 0 ≤ T) (nz : 0 ≤ z) :
    0 ≤ ask δ z T := div_nonneg (by positivity) (sub_nonneg.mpr ud.le)

theorem quote (m : Plan G X Y w l t g δ z γ 0 0 c k e T K P J H D)
    (ld : 0.001 ≤ δ) (ud : δ ≤ 0.00625) (pz : 0 < z) (uz : z ≤ 0.078)
    (ut : T ≤ 0.556) (req : γ = ask δ z T) :
    k ≤ 1.35*z ∧ z ≤ D.total+γ*D.defect Y w l+loss δ z T γ := by
  have sd : δ < 1 := by linarith
  have pk := m.powerful (req.symm ▸ high_price m.survey.lo sd (m.nE.trans m.et) pz.le) sd
  have v : Frame δ z γ c k (k/z) T K P (variance Y w t) :=
    ⟨ld,ud,pz,uz,m.edge,pk,div_mul_cancel₀ _ pz.ne',m.nE.trans m.et,ut,req,m.nE,m.et,
      m.nP,var_nn m.book.cut m.pos,by linarith only [m.narrow,ld,uz],
      by linarith only [m.budget,m.nP]⟩
  rcases le_total (k/z) 1.35 with h|h
  · obtain ⟨a,y⟩ := v.low (J:=J) (H:=H) (e:=e) h
    have b := m.apply_claim pk (a:=a) (R:=loss δ z T γ) (by simpa using y)
    rw [paid_eq] at b
    exact ⟨(div_le_iff₀ pz).mp h, by simpa using b⟩
  obtain ⟨a,y⟩ := v.high (J:=J) (H:=H) (e:=e) h
  have b := m.apply_claim pk (a:=a) (R:=0) (by simpa using y)
  linarith only [m.bad,b]


structure Offer (D : Arcs V W) (G : Web V) (Y : Finset V) (w l : V → ℝ)
    (δ z T d : ℝ) : Prop where
  valid : D.Valid G Y w δ
  kind : d = 0 ∨ d = 1
  small : D.total ≤ z
  gain : (1.5+0.4*d)*D.total^2 ≤ z^2+D.returned G Y+gone G Y (w-D.pay)
  cost : z ≤ D.total+ask δ z T*D.defect Y w l+d*loss δ z T (ask δ z T)

lemma cheap [Fintype V] (v : D.Pattern G Y C w δ) (q : D.total ≤ z)
    (paid : z ≤ D.total+ask δ z T*D.defect Y w l) : Offer D G Y w l δ z T 0 := by
  refine ⟨v.toValid,Or.inl rfl,q,?_,by simpa using paid⟩
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ v.residual)
  linarith only [a,pow_le_pow_left₀ v.total_nn q 2,Savings.half v]

lemma obtain_offer [Fintype V] (h : System G X w l δ a) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (ld : 0.001 ≤ δ) (ud : δ ≤ 0.00625) (pz : 0 < z) (uz : z ≤ 0.078)
    (len : lengthCost X w l = T) (ut : T ≤ 0.556) :
    ∃ (D : Arcs V (V × V)) (d : ℝ), Offer D G Y w l δ z T d := by
  have sd : δ < 1 := by linarith
  have nd : 0 ≤ δ := by linarith
  have nt : 0 ≤ T := len ▸ len_nonneg h.pos.nn h.len
  let γ := ask δ z T
  have ng : 0 ≤ γ := nask nd sd nt pz.le
  have pl (v : V → ℝ) : Nonneg Y (price G X Y w l z γ 0 0 v) := by
    intro i hi
    simpa only [price,zero_mul,add_zero] using mul_nonneg ng (sub_nonneg.mpr (h.len _ (sub hi)))
  have pw := h.pos.mono sub
  obtain ⟨t,g,P,D,r,s⟩ := acquire G pw _ (continuous_price ..) pl sd
    (by norm_num : (0.49998:ℝ) < 1/2)
  rcases le_total z D.total with m|m
  · obtain ⟨E,b,q,_⟩ := r.pat.thin sd.le pz m
    exact ⟨E,0,cheap b q.le (q.symm.le.trans (le_add_of_nonneg_right
      (mul_nonneg ng (b.defect_nn fun i hi => h.len _ (sub hi)))))⟩
  rcases le_or_gt z (D.total+D.margin Y w (price G X Y w l z γ 0 0 t)) with ok|bad
  · rw [paid_eq] at ok
    exact ⟨D,0,cheap r.pat m (by simpa using ok)⟩
  have wide : Wide G X w (1+(-1)) := by
    intro I sub' _
    simpa using sum_nonneg (s:=cover G X I) (f:=w)
      (fun i hi => h.pos.nn i (mem_filter.mp hi).1)
  let c := ∑ i ∈ part Y t,main w t i
  let k := ∑ i ∈ tail Y t,rem w t i
  have y : Survey G X Y w l t δ c k (1+(-1)) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,nd,sd.le⟩
  have pr : Plan G X Y w l t g δ z γ 0 0 c k (-1) T (lengthCost (part Y t) (main w t) l) P
      (∑ i ∈ part Y t, main w t i * surplus G X w z i)
      (∑ i ∈ X,w i * surplus G X w z i) D :=
    ⟨y,r,s,pz.le,ng,le_rfl,le_rfl,(r.cut.total w).trans mass,mi,le_rfl,rfl,rfl,bad⟩
  obtain ⟨sm,paid⟩ := quote pr ld ud pz uz ut rfl
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,m,?_,by simpa only [one_mul] using paid⟩
  have u := (rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat s (by linarith : δ ≤ 0.06) m (by linarith : z ≤ 0.224)
    (by linarith only [u,pz])
  have en := sav.tight (a:=1.35) (by linarith only [u]) (by norm_num)
  linarith only [en,sq_nonneg D.total]


def speed (d q : ℝ) := 2-(2.5-0.4*d)*q

theorem arrange [Fintype W] (h : System G X w l δ (a+1)) (sub : Y ⊆ X)
    (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (v : Offer D G Y w l δ z T d) :
    ∃ R, Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        speed d D.total*D.total ≤ energy G X w (a+1) := by
  obtain ⟨R,e,s⟩ := v.valid.save_order
  have t : 0 ≤ D.margin Y w (surplus G X w z) :=
    v.valid.margin_nn fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  refine ⟨R,e,?_⟩
  unfold speed
  linarith only [v.valid.ordered_drop sub h.pos.nn a mass (R:=R) s,t,v.gain]

lemma def_le (h : System G X w l δ a) (sub : Y ⊆ X)
    (v : D.Valid G Y w δ) : D.defect Y w l ≤ lengthCost X w l := by
  apply le_trans _ (len_mono h.pos.nn h.len sub)
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (sub_le_self _ (v.pay_nn _)) (sub_nonneg.mpr (h.len i (sub hi)))

lemma scalar {A b m : ℝ} (pd : 0 < δ) (ud : δ ≤ 0.00625) (bm : 2 ≤ b)
    (ge : b ≤ m) (mu : m ≤ b+2*δ) (nt : 0 ≤ T) (nt' : 0 ≤ A)
    (u : A+1.8*T ≤ 1) (pz : 0 < z)
    (av : m*(1+z) ≤ A+2*m-b)
    (test : m*(1+z) ≤ (1-δ)*m+δ*(m+T)^2) :
    z ≤ 0.078 ∧ z^2 ≤ δ*(A+2*δ+0.30*z) ∧ 2*z ≤ A+2*δ := by
  have pm : 0 < m := by linarith
  have ut : T ≤ 0.556 := by linarith
  have h : b*z ≤ A+2*δ := by
    linarith only [av,mu,mul_le_mul_of_nonneg_right ge pz.le]
  have j : 2*z ≤ A+2*δ := by linarith only [h,mul_le_mul_of_nonneg_right bm pz.le]
  have i : z ≤ δ*(b-0.9875+2.28*T) := by
    have t : T^2 ≤ 0.28*m*T := by
      linarith only [mul_le_mul_of_nonneg_right (by linarith : T ≤ 0.28*m) nt]
    apply le_of_mul_le_mul_left _ pm
    linarith only [test,mul_le_mul_of_nonneg_left t pd.le,
      mul_le_mul_of_nonneg_left (by linarith only [ud,mu] : m ≤ b+0.0125)
        (mul_nonneg pd.le pm.le)]
  have k : z^2 ≤ δ*(A+2*δ+(-0.9875+2.28*T)*z) := by
    linarith only [mul_le_mul_of_nonneg_left h pd.le,mul_le_mul_of_nonneg_left i pz.le]
  refine ⟨?_,?_,j⟩
  · have v : z ≤ 0.51 := by linarith
    by_contra! e
    have y : A+2*δ+(-0.9875+2.28*T)*z ≤ 0.94 := by
      linarith only [u,ud,e,mul_le_mul_of_nonneg_left v nt,nt]
    linarith only [k,ud,mul_le_mul_of_nonneg_left y pd.le,pow_le_pow_left₀ (by norm_num) e.le 2]
  linarith only [k,mul_le_mul_of_nonneg_left (by linarith only [ut] : -0.9875+2.28*T ≤ 0.30)
    (mul_nonneg pd.le pz.le)]

def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a+1.8*lengthCost X w l ≤ 1

lemma bounded (h : System G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (pd : 0 < δ) (ud : δ ≤ 0.00625) (ba : 2 ≤ a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X, w i) ≤ (a:ℝ)+2*δ)
    (range : Safe G X w l a) (pz : 0 < z) :
    z ≤ 0.078 ∧ z^2 ≤ δ*(energy G X w a + 2*δ + 0.30*z) ∧
      2*z ≤ energy G X w a+2*δ :=
  scalar pd ud (by exact_mod_cast ba) ge up (len_nonneg h.pos.nn h.len) (h.energy_nn (by omega))
    range pz (by unfold energy; linarith only [h.avg mi]) ((h.avg mi).trans h.test)

end Climb

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Climb
open Bright
def phi (A T : ℝ) := 1.2*A + 0.49*A^2 + (2.052+T+1.44*A)*T
def fee (δ z T : ℝ) := 0.35*z*z+1.25*δ*z+0.009*δ+0.46*ask δ z T*T
def benefit (A T q h : ℝ) :=
  h*(1.2+0.98*A+1.44*T)-(2.052+2*T+1.44*A)+q*(h*(1.44-0.49*h)-1)

structure Zone (δ A T z : ℝ) : Prop where
  pd : 0 < δ
  ud : δ ≤ 0.00625
  na : 0 ≤ A
  nt : 0 ≤ T
  cap : A+1.8*T ≤ 1
  nz : 0 ≤ z
  uz : z ≤ 0.078
  line : 2*z ≤ A+2*δ
  curve : z^2 ≤ δ*(A+2*δ+0.30*z)

namespace Law
variable {δ A T z A' T' Δ q d h : ℝ}

def left (A T z : ℝ) :=
  0.334+0.166*A-0.054*T-0.468*T^2-z*(3.967+2.058*A+3.958*T+0.468*T^2)

lemma univariate (nz : 0 ≤ z) (uz : z ≤ 0.078) :
    let a := 160*z^2-0.0125-0.3*z
    0 ≤ left a ((1-a)*5/9) z := by
  dsimp only [left]
  have b (x y : ℝ) (p : 0 ≤ x) (q : 0 ≤ y) :
      0 ≤ x^5 ∧ 0 ≤ x^4*y ∧ 0 ≤ x^3*y^2 ∧ 0 ≤ x^2*y^3 ∧ 0 ≤ x*y^4 ∧ 0 ≤ y^5 :=
    by repeat' first | apply And.intro | positivity
  rcases le_total z 0.04 with m|m
  · obtain ⟨a,b,c,d,e,f⟩ := b z (0.04-z) nz (sub_nonneg.mpr m)
    linarith only [a,b,c,d,e,f]
  obtain ⟨a,b,c,d,e,f⟩ := b (z-0.04) (0.078-z) (sub_nonneg.mpr m) (sub_nonneg.mpr uz)
  linarith only [a,b,c,d,e,f]

lemma decrease {B : ℝ} (nz : 0 ≤ z) (ua : A ≤ 1) (ab : B ≤ A) :
    left B ((1-B)*5/9) z ≤ left A ((1-A)*5/9) z := by
  have n := sub_nonneg.mpr ab
  have t : 0 ≤ 2-A-B := by linarith
  unfold left
  linarith only [n,mul_nonneg n t,mul_nonneg n nz,mul_nonneg (mul_nonneg n t) nz]

lemma short {U : ℝ} (nz : 0 ≤ z) (nt : 0 ≤ T) (tu : T ≤ U) :
    left A U z ≤ left A T z := by
  have s := pow_le_pow_left₀ nt tu 2
  unfold left
  linarith only [tu,s,mul_le_mul_of_nonneg_left tu nz,mul_le_mul_of_nonneg_left s nz]


variable (r : Zone δ A T z)
include r

lemma ut : T ≤ 0.556 := by linarith only [r.cap,r.na]
lemma ua : A ≤ 1 := by linarith only [r.cap,r.nt]
lemma sd : δ < 1 := by linarith only [r.ud]
lemma quad : 160*z^2-0.0125-0.3*z ≤ A := by
  have n : 0 ≤ A+2*δ+0.30*z := by linarith only [r.na,r.pd,r.nz]
  linarith only [r.curve,mul_le_mul_of_nonneg_right r.ud n,r.ud]
lemma margin : 0 ≤ left A T z :=
  (univariate r.nz r.uz).trans ((decrease r.nz (ua r) (quad r)).trans
    (short r.nz r.nt (by linarith only [r.cap])))

lemma ng : 0 ≤ ask δ z T := nask r.pd.le (sd r) r.nt r.nz
lemma standard : ask δ z T ≤ 1.0063*δ*(2+T)*(1+z) := by
  rw [ask,div_le_iff₀ (sub_pos.mpr (sd r))]
  have p := r.pd
  have n := r.nt
  have m := r.nz
  have t : 0 ≤ δ*(2+T)*(1+z) := by positivity
  linarith only [mul_le_mul_of_nonneg_left r.ud t,t]

lemma ask_low : ask δ z T*T ≤ 0.0097 := by
  have p := r.pd
  have n := r.nt
  have m := r.nz
  refine (mul_le_mul_of_nonneg_right (standard r) n).trans ?_
  calc
    1.0063*δ*(2+T)*(1+z)*T ≤ 1.0063*0.00625*(2+0.556)*(1+0.078)*0.556 := by
      gcongr
      all_goals first | exact r.ud | exact r.uz | exact ut r
    _ ≤ _ := by norm_num

lemma nf : 0 ≤ fee δ z T := by
  have := r.pd
  have := r.nt
  have := r.nz
  have := ng r
  unfold fee
  positivity

lemma fee_line : fee δ z T ≤ 0.00455+0.0355*z := by
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left r.uz r.nz,mul_le_mul_of_nonneg_right r.ud r.nz,
    r.ud,r.nz,ask_low r]

lemma uf : fee δ z T ≤ 0.0074 := by linarith only [fee_line r,r.uz]

lemma tangent : 2.65*z ≤ 0.023+0.986*A := by
  rcases le_total z 0.0145 with e|e
  · linarith only [e,r.line,r.ud]
  linarith only [e,quad r,sq_nonneg (z-0.0145)]

lemma paid : ask δ z T ≤ δ*(1-fee δ z T)*(2.052+T+A) := by
  rw [ask,div_le_iff₀ (sub_pos.mpr (sd r))]
  have n : 0 ≤ 2.052+T+A := by linarith only [r.na,r.nt]
  have k : 0.9892-0.0355*z ≤ (1-δ)*(1-fee δ z T) := by
    linarith only [fee_line r,r.ud,mul_nonneg r.pd.le (nf r)]
  rw [mul_assoc δ, mul_assoc δ, mul_assoc δ]
  apply mul_le_mul_of_nonneg_left _ r.pd.le
  linarith only [mul_le_mul_of_nonneg_right k n,tangent r,ut r,
    mul_le_mul_of_nonneg_left (ut r) r.nz,mul_le_mul_of_nonneg_right r.uz r.na,r.nz,r.na]


def levy (A T z : ℝ) :=
  0.014+0.354*A+0.934*T+0.468*T^2+z*(1.367+0.934*T+0.468*T^2)

lemma tax : 1.0075*fee δ z T ≤ δ*levy A T z := by
  have c : z^2 ≤ δ*(A+0.0125+0.30*z) := by
    linarith only [r.curve,mul_le_mul_of_nonneg_left r.ud r.pd.le]
  have t := mul_le_mul_of_nonneg_right (standard r) r.nt
  unfold fee levy
  have p := r.pd
  have n := r.nt
  have m := r.nz
  have a := r.na
  linarith only [p,c,t,mul_nonneg p.le n,mul_nonneg p.le (sq_nonneg T),mul_nonneg p.le m,
    mul_nonneg p.le (mul_nonneg m n),mul_nonneg p.le (mul_nonneg m (sq_nonneg T)),mul_nonneg p.le a]

lemma goal (_nq : 0 ≤ q) (uq : q ≤ z) :
    levy A T z ≤ benefit A T q (speed 1 q) := by
  have q1 : q ≤ 0.078 := uq.trans r.uz
  have t : 0 ≤ 1.092*q^2-2.1609*q^3 := by
    linarith only [sq_nonneg q,mul_le_mul_of_nonneg_right q1 (sq_nonneg q)]
  have e := margin r
  unfold left at e
  unfold levy benefit speed
  linarith only [e,uq,mul_le_mul_of_nonneg_left uq r.na,mul_le_mul_of_nonneg_left uq r.nt,t]

lemma free (_nq : 0 ≤ q) (uq : q ≤ z) :
    0 ≤ benefit A T q (speed 0 q) := by
  have q1 := uq.trans r.uz
  unfold benefit speed
  linarith only [q1,r.na,r.nt,sq_nonneg q,mul_le_mul_of_nonneg_left q1 r.na,
    mul_le_mul_of_nonneg_left q1 r.nt,mul_le_mul_of_nonneg_left q1 (sq_nonneg q)]

lemma kept (b : d = 0 ∨ d = 1) (nq : 0 ≤ q) (uq : q ≤ z) :
    d*fee δ z T ≤ δ*(1-d*fee δ z T)*benefit A T q (speed d q) := by
  rcases b with rfl|rfl
  · simpa only [zero_mul,sub_zero,mul_one] using mul_nonneg r.pd.le (free r nq uq)
  have h : 0 ≤ 1.0075*(1-fee δ z T)-1 := by linarith only [uf r]
  have n : 0 ≤ levy A T z := by
    have := r.na
    have := r.nt
    have := r.nz
    unfold levy
    positivity
  have l := (tax r).trans (mul_le_mul_of_nonneg_left (goal r nq uq) r.pd.le)
  have y := mul_nonneg h (mul_nonneg r.pd.le (n.trans (goal r nq uq)))
  linarith only [l,y]

lemma charged (b : d = 0 ∨ d = 1) :
    ask δ z T ≤ δ*(1-d*fee δ z T)*(2.052+T+A) := by
  rcases b with rfl|rfl
  · linarith only [paid r,mul_nonneg (mul_nonneg r.pd.le (nf r))
      (show 0 ≤ 2.052+T+A by linarith only [r.na,r.nt])]
  simpa only [one_mul] using paid r


omit r in
lemma mono (na : 0 ≤ A') (nt : 0 ≤ T') (le : A' ≤ A) (lt : T' ≤ T) :
    phi A' T' ≤ phi A T := by
  unfold phi
  linarith only [le,lt,pow_le_pow_left₀ na le 2,pow_le_pow_left₀ nt lt 2,
    mul_le_mul le lt nt (na.trans le)]

omit r in
lemma payment (na : 0 ≤ A') (nt : 0 ≤ T') (nq : 0 ≤ q) (nd : 0 ≤ Δ)
    (ud : Δ ≤ T) (uh : h ≤ 2) (u : A'+h*q ≤ A) (v : T' = T+q-Δ) :
    q*benefit A T q h + Δ*(2.052+T+A) ≤ phi A T-phi A' T' := by
  have g : A' ≤ A-h*q := by linarith
  have m := mono na nt g v.le
  have k : 0 ≤ T-Δ+2*q+1.44*(A-h*q)-A := by
    linarith only [ud,mul_le_mul_of_nonneg_right uh nq,na,u]
  unfold benefit
  unfold phi at *
  linarith only [m,mul_nonneg nd k]

lemma rate (b : d = 0 ∨ d = 1) (nq : 0 ≤ q) (uq : q ≤ z) :
    1.8 ≤ speed d q ∧ speed d q ≤ 2 := by
  unfold speed
  rcases b with rfl|rfl <;> constructor <;> linarith only [nq,uq,r.uz]

theorem move (b : d = 0 ∨ d = 1) (na : 0 ≤ A') (nt : 0 ≤ T') (nq : 0 ≤ q)
    (uq : q ≤ z) (nd : 0 ≤ Δ) (ud : Δ ≤ T) (u : A'+speed d q*q ≤ A) (v : T' = T+q-Δ)
    (k : z ≤ q+ask δ z T*Δ+d*loss δ z T (ask δ z T)) :
    z-q ≤ δ*(phi A T-phi A' T') := by
  have p : 0 < 1-d*fee δ z T := by
    rcases b with rfl|rfl <;> linarith only [uf r]
  apply le_of_mul_le_mul_left _ p
  have m := payment na nt nq nd ud (rate r b nq uq).2 u v
  have e : loss δ z T (ask δ z T) = z*fee δ z T := rfl
  rw [e] at k
  linarith only [k,mul_le_mul_of_nonneg_left m (mul_nonneg r.pd.le p.le),
    mul_le_mul_of_nonneg_left (kept r b nq uq) nq,mul_le_mul_of_nonneg_left (charged r b) nd]

omit r in
lemma cap (na : 0 ≤ A) (nt : 0 ≤ T) (u : A+1.8*T ≤ 1) : phi A T ≤ 1.69 := by
  unfold phi
  linarith only [u,mul_le_mul_of_nonneg_left u na,mul_le_mul_of_nonneg_left u nt,nt,
    mul_nonneg na nt,sq_nonneg T]

omit r in
lemma nonneg (na : 0 ≤ A) (nt : 0 ≤ T) : 0 ≤ phi A T := by unfold phi; positivity

end Law
end Climb

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Climb
open Arcs
variable {z d T : ℝ}

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  (∑ i ∈ X, w i) ≤ (a:ℝ)+δ*phi (energy G X w a) (lengthCost X w l)

lemma reduce (h : System G X w l δ a) (pa : 0 < a) (pd : 0 < δ) (ud : δ ≤ 1)
    (box : Box G X w l δ) (ok : Safe G X w l a)
    (bound : ∀ v, System G X v l δ a → Box G X v l δ → Safe G X v l a →
      (a:ℝ) < ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+2*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have nn := len_nonneg h.pos.nn h.len
  rcases le_or_gt (∑ i ∈ X,w i) (a:ℝ) with sm|big
  · exact sm.trans (le_add_of_nonneg_right (mul_nonneg pd.le (Law.nonneg (h.energy_nn pa) nn)))
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+2*δ) with sm|lg
  · exact bound _ h box ok big sm
  obtain ⟨v,d,b,e,y,t⟩ := Strong.cut_weights h pa box ud (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l a := by
    unfold Safe at *
    linarith only [ok,y,t]
  have z := bound _ d b s (by rw [e]; linarith) e.le
  have c := Law.cap (d.energy_nn pa) (len_nonneg d.pos.nn d.len) s
  unfold Target at z
  linarith only [e,z,pd,mul_le_mul_of_nonneg_left c pd.le]

lemma first (h : System G X w l δ 1) (gap : Sharp.Gap X l) (pd : 0 < δ) (ud : δ ≤ 0.00625) :
    Target G X w l δ 1 := by
  have n := h.energy_nn (by decide)
  have nt := len_nonneg h.pos.nn h.len
  have j := Sharp.last h gap pd.le (by linarith : δ ≤ 0.06) rfl
  unfold Target phi
  rw [Nat.cast_one]
  apply j.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ pd.le)
  linarith only [n,nt,sq_nonneg (energy G X w 1),mul_nonneg n nt,
    mul_le_mul_of_nonneg_right ud nt]

def Next (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ : ℝ) :=
  ∃ (W : Type) (_fw : Fintype W) (G' : Web W) (X' : Finset W) (w' l' : W → ℝ),
    System G' X' w' l' δ a ∧ Box G' X' w' l' δ ∧ Sharp.Gap X' l' ∧ Safe G' X' w' l' a ∧
    (Target G' X' w' l' δ a → Target G X w l δ (a+1))

lemma go [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (u : Zone δ (energy G X w (a+1)) (lengthCost X w l) z)
    (v : Offer D G (row G X x) w l δ z (lengthCost X w l) d) : Next G X w l a δ := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := arrange h sub n mi v
  have t := v.valid.ordered_step h hx er
  have r := Law.rate u v.kind v.valid.total_nn v.small
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  refine ⟨_,inferInstance,_,_,_,_,t,v.valid.box box sub R,gap.update v.valid.toReady sub,?_,?_⟩
  · unfold Safe
    linarith only [u.cap,e,nd,s,mul_le_mul_of_nonneg_right r.1 v.valid.total_nn]
  intro tail
  have m := Law.move u v.kind (t.energy_nn pa) (len_nonneg t.pos.nn t.len)
    v.valid.total_nn v.small nd (def_le h sub v.valid) s e v.cost
  unfold Target at *
  rw [new_total D sub,n] at tail
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [tail,m]


lemma skip [Fintype V] (h : System G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (safe : Safe G X w l (a+1)) (pa : 0 < a) (pd : 0 < δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : z ≤ 0) : Next G X w l a δ := by
  have sub := row_sub G X x
  have v := Loss.empty G (h.pos.mono sub) δ
  obtain ⟨R,er,s⟩ := Upper.arranged h v sub n mi
  have t := v.ordered_step h hx er
  have e := v.new_length sub w l
  rw [empty_total] at s e
  have nd := v.defect_nn (fun i hi => h.len _ (sub hi))
  refine ⟨_,inferInstance,_,_,_,_,t,v.box box sub R,gap.update v.toReady sub,?_,?_⟩
  · unfold Safe at *
    linarith only [safe,s,sq_nonneg z,e,nd]
  intro tail
  have m := Law.mono (t.energy_nn pa) (len_nonneg t.pos.nn t.len)
    (show _ ≤ energy G X w (a+1) by linarith only [s,sq_nonneg z])
    (show _ ≤ lengthCost X w l by linarith only [e,nd])
  unfold Target at *
  rw [new_total (Arcs.empty V) sub,n,empty_total] at tail
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [tail,mul_le_mul_of_nonneg_left m pd.le,nz]

theorem target [Fintype V] (h : System G X w l δ a) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (pa : 0 < a) (ld : 0.001 ≤ δ) (ud : δ ≤ 0.00625)
    (ok : Safe G X w l a) : Target G X w l δ a := by
  have pd : 0 < δ := by linarith
  induction a generalizing V with
  | zero => omega
  | succ a ih =>
    by_cases e : a = 0
    · subst a; exact first h gap pd ud
    have u : 0 < a := by omega
    apply reduce h pa pd (by linarith) box ok
    intro v t b safe gt up
    have total := lt_trans (by positivity : (0:ℝ) < ↑(a+1)) gt
    obtain ⟨x,z,hx,n,mi⟩ := t.min_row total
    have step : Next G X v l a δ := by
      rcases le_or_gt z 0 with small|pz
      · exact skip t b gap safe u pd hx n mi small
      obtain ⟨uz,curve,line⟩ := bounded t mi pd ud (by omega) gt.le up safe pz
      have zone : Zone δ (energy G X v (a+1)) (lengthCost X v l) z :=
        ⟨pd,ud,t.energy_nn pa,len_nonneg t.pos.nn t.len,safe,pz.le,uz,line,curve⟩
      obtain ⟨D,d,f⟩ := obtain_offer t b (row_sub _ _ _) n mi ld ud pz uz rfl (Law.ut zone)
      exact go t b gap u hx n mi zone f
    obtain ⟨_,_,_,_,_,_,h',b',g',s',end'⟩ := step
    exact end' (ih h' b' g' u s')


def boost (δ : ℝ) := 0.69-2.4*δ

lemma opening {A q : ℝ} (pd : 0 < δ) (ud : δ ≤ 0.00625)
    (pz : δ ≤ z) (uz : z ≤ 0.078) (curve : z^2+3*δ*z ≤ δ)
    (eq : q = z+boost δ*δ) (na : 0 ≤ A)
    (u : A+2*q+z^2-11/3*q^2 ≤ 1-δ+δ^2) :
    A+1.8*q ≤ 1 ∧ phi A q < 1+boost δ := by
  have h : z+0.67*δ ≤ q := by
    unfold boost at eq
    linarith only [eq,mul_le_mul_of_nonneg_left ud pd.le,pd]
  have g : q ≤ z+0.69*δ := by
    unfold boost at eq
    linarith only [eq,sq_nonneg δ]
  have nz := pd.le.trans pz
  have nq : 0 ≤ q := by linarith only [nz,pd,h]
  have j := pow_le_pow_left₀ nq g 2
  have k : 8/3*z^2 ≤ 0.2*z+0.12*δ := by
    rcases le_total z 0.075 with a|a
    · linarith only [mul_le_mul_of_nonneg_left a nz,pd]
    have x : 0.075*z ≤ δ := by
      linarith only [mul_le_mul_of_nonneg_right a nz,curve,mul_nonneg pd.le nz]
    linarith only [x,mul_le_mul_of_nonneg_left uz nz,nz]
  have s : A+1.8*q ≤ 1 := by
    linarith only [u,j,k,h,mul_le_mul_of_nonneg_left uz pd.le,mul_le_mul_of_nonneg_left ud pd.le,pd]
  refine ⟨s,?_⟩
  have y : phi A q ≤ 1.69*(A+1.8*q)-0.41*q := by
    unfold phi
    linarith only [mul_le_mul_of_nonneg_left s na,mul_le_mul_of_nonneg_left s nq,nq,
      mul_nonneg na nq,sq_nonneg q]
  unfold boost
  linarith only [y,u,j,h,mul_le_mul_of_nonneg_right ud nz,mul_le_mul_of_nonneg_left ud pd.le,
    mul_le_mul_of_nonneg_left uz nz,pz,pd]

theorem launch [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (ld : 0.001 ≤ δ) (ud : δ ≤ 0.00625)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X, w i) = ((a+1:ℕ):ℝ) + δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x, w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (pz : δ ≤ z) (curve : z^2+3*δ*z ≤ δ)
    (v : D.Pattern G (row G X x) C w δ) (gain : D.total = z+boost δ*δ) : False := by
  have pd : 0 < δ := by linarith
  have safe : Safe G X w l (a+1) := by
    unfold Safe
    linarith only [en,lt,pd,mul_le_mul_of_nonneg_left ud pd.le]
  have uz := (bounded h mi pd ud (by omega) (by linarith only [size,pd])
    (by linarith only [size,pd]) safe (pd.trans_le pz)).1
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := Upper.arranged h v sub n mi
  have t := v.ordered_step h hx er
  obtain ⟨u,c⟩ := opening pd ud pz uz curve gain (t.energy_nn pa) (s.trans en)
  have line := v.new_length sub w l
  have eq := def_le h sub v.toValid
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line eq
  rw [le_antisymm eq nt,zero_add,sub_zero] at line
  have b := target t (v.box box sub R) (gap.update v.toReady sub) pa ld ud
    (by unfold Safe; rwa [line])
  unfold Target at b
  rw [line,D.new_total sub,size,n,gain,Nat.cast_add,Nat.cast_one] at b
  rw [gain] at c
  linarith only [b,mul_lt_mul_of_pos_left c pd]

end Climb

end
end Packet617

/- Integer estimates for the first reduction. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Launch

variable {V W : Type} {X Y C J L S H : Finset V} {x y i : V} 
  {r a Z d K : ℕ} {δ P u k f c α β b F : ℝ} {g e : V → ℝ}
  {G : Web V} {D : Arcs V W} {N : SimpleGraph V}

namespace Window
open Climb
variable {p T U A B w s y M t h R D X : ℝ}

lemma clip (r : Lens δ P u b) (pn : 0 ≤ δ*P) (d : c*w ≤ 0.24999)
    (pw : 0 < w) (ww : 1-u ≤ w) :
    b ≤ 0.75001-c*(1-u) + δ*P/w := by
  rcases eq_or_lt_of_le (sub_nonneg.mpr r.one) with a|a
  · rw [← a]
    linarith only [r.cap, div_nonneg pn pw.le]
  have j := r.raw _ a
  have k : b ≤ 0.5+δ*P/(1-u) := by
    apply le_of_mul_le_mul_left _ a
    linarith only [j]
  rcases le_or_gt (δ*P/(1-u)) 0.24999 with i|i
  · apply le_of_mul_le_mul_left _ pw
    rw [mul_add,mul_div_cancel₀ _ pw.ne']
    linarith only [mul_le_mul_of_nonneg_left k pw.le,mul_le_mul_of_nonneg_right d a.le,
      mul_le_mul_of_nonneg_right i (sub_nonneg.mpr ww),mul_div_cancel₀ (δ*P) a.ne',pw]
  apply le_of_mul_le_mul_left _ pw
  rw [mul_add,mul_div_cancel₀ _ pw.ne']
  linarith only [mul_le_mul_of_nonneg_left r.cap pw.le,mul_le_mul_of_nonneg_right d a.le,
    (lt_div_iff₀ a).mp i]

structure CoreLine (w c T s y : ℝ) : Prop where
  pw : 0 < w
  pc : 0 < c
  ut : T ≤ 1
  ps : 0 < s
  us : s ≤ 1
  main : s ≤ c*(1-y+s*y)
  cost : w+4.01*c*w*s ≤ s
  cut : 8.02*c*w ≤ 1
  endpt : 2*w*(8.02*w) ≤ (1-T+2*w)*(8.02*w*c*T+y-T)

lemma center (r : Lens δ P u b) (pn : 0 ≤ δ*P) (l : CoreLine w c T s y)
    (sm : u ≤ T) : b ≤ c*u+δ*P/w := by
  obtain ⟨Y,hY,uY,br⟩ := r.light
  have pw := l.pw
  have pc := l.pc
  have ps := l.ps
  rcases le_or_gt Y y with z|z
  · have a : s ≤ c*(1-Y+s*Y) := by
      linarith only [l.main,mul_nonneg pc.le
        (mul_nonneg (sub_nonneg.mpr l.us) (sub_nonneg.mpr z))]
    have p : 0 < 1-Y+s*Y := pos_of_mul_pos_right (ps.trans_le a) pc.le
    have e : b-δ*P/s ≤ c*Y := by
      apply le_of_mul_le_mul_left _ p
      linarith only [br s ps l.us,mul_le_mul_of_nonneg_right a (r.nonneg.trans hY)]
    have f : δ*P/s+4.01*c*(δ*P) ≤ δ*P/w := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right l.cost pn]
    linarith only [e,f,mul_le_mul_of_nonneg_left uY pc.le]
  have ps' : 0 < 2*w := by positivity
  have n : 0 < 1-T+2*w := add_pos_of_nonneg_of_pos (sub_nonneg.mpr l.ut) ps'
  have a : b-δ*P/(2*w) ≤ 2*w/(1-T+2*w) :=
    le_trans ((le_div_iff₀' (by linarith only [n,sm])).mpr (r.raw _ ps'))
      (div_le_div_of_nonneg_left ps'.le n (by linarith only [sm]))
  have m : 2*w/(1-T+2*w) ≤ c*u+δ*P/(2*w) := by
    rw [div_le_iff₀ n]
    have k : 8.02*w*c*T+y-T ≤ 8.02*w*(c*u+δ*P/(2*w)) := by
      have j : 8.02*w*(δ*P/(2*w)) = 4.01*δ*P := by field_simp; ring
      linarith only [j,uY,z,mul_nonneg (sub_nonneg.mpr l.cut) (sub_nonneg.mpr sm)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 8.02*w)
    linarith only [l.endpt,mul_le_mul_of_nonneg_left k n.le]
  linarith only [a,m,show δ*P/(2*w)+δ*P/(2*w) = δ*P/w by ring]


lemma raw (r : Lens δ P u b) (pw : 0 < w) (pc : 0 < c)
    (x : T ≤ u) (z : u ≤ U) (a : w ≤ c*T*(1-T+w)) (d : w ≤ c*U*(1-U+w)) :
    b ≤ c*u+δ*P/w := by
  have k : w ≤ c*u*(1-u+w) := by
    rcases eq_or_lt_of_le (x.trans z) with m|m
    · rw [le_antisymm z (m.ge.trans x)] at *
      exact d
    apply le_of_mul_le_mul_left _ (sub_pos.mpr m)
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr z),
      mul_le_mul_of_nonneg_left d (sub_nonneg.mpr x),
      mul_nonneg pc.le (mul_nonneg (mul_nonneg (sub_nonneg.mpr x)
        (sub_nonneg.mpr z)) (sub_nonneg.mpr m.le))]
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos (sub_nonneg.mpr r.one) pw)
  linarith only [r.raw w pw,k]

lemma universal (r : Lens δ P u b) (pn : 0 ≤ δ*P) :
    b ≤ 0.751*u+δ*P/0.15 := by
  rcases le_total u 0.3 with x|x
  · exact center r pn (s:=0.3) (y:=0.65) (by constructor <;> norm_num) x
  rcases le_total u 0.85 with y|y
  · exact raw r (by norm_num) (by norm_num) x y (by norm_num) (by norm_num)
  linarith only [clip r pn (c:=0.751) (w:=0.15) (by norm_num) (by norm_num) (by linarith)]


structure ListData (L : Finset V) (e v : V → ℝ) (Z d : ℕ) (δ P : ℝ) : Prop where
  zd : 1 ≤ d
  zp : 1 ≤ Z
  size : L.card = Z+d
  pd : 0 < δ
  ud : δ ≤ 0.00625
  step : (Z:ℝ)*((Z:ℝ)+3)*δ ≤ 1
  np : 0 ≤ P
  localCost : ∀ i ∈ L, Lens δ P (v i) (e i)
  cum : ∀ S ⊆ L, (∑ i ∈ S, v i) ≤ d+δ*(S.card:ℝ)*(S.card+1)/2
  few : ∀ S ⊆ L, S.card=d →
    (∑ i ∈ S, v i) + δ*(max (Z:ℝ) 3) ≤ d+δ*(d:ℝ)*(d-1)/2
  high : (d:ℝ)-boost δ+P ≤ ∑ i ∈ L, e i


namespace ListData
variable {v : V → ℝ} (m : ListData L e v Z d δ P)
include m

lemma coarse : d-0.69+P ≤ ∑ i ∈ L,e i := by
  have t := m.high
  unfold boost at t
  linarith only [t,m.pd]

lemma sizeR : (L.card:ℝ)=Z+(d:ℝ) := by exact_mod_cast m.size
lemma load : 0.24999*(L.card:ℝ)+P ≤ Z+0.69 := by
  have hi := sum_le_sum (s:=L) fun i hi => (m.localCost i hi).cap
  rw [sum_const,nsmul_eq_mul] at hi
  linarith only [m.coarse,m.sizeR,hi]

lemma zd_max : (Z:ℝ)*δ ≤ 0.069 := by
  by_cases z : Z ≤ 11
  · have x : (Z:ℝ) ≤ 11 := by exact_mod_cast z
    linarith only [mul_le_mul x m.ud m.pd.le (by norm_num)]
  have x : (12:ℝ) ≤ Z := by exact_mod_cast (show 12 ≤ Z by omega)
  have p := m.pd
  linarith only [m.step,mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ (Z:ℝ)*δ)]

lemma grid : δ*(L.card:ℝ)*(L.card+1) ≤
      1+(d:ℝ)*((L.card:ℝ)*δ+(Z:ℝ)*δ+δ)-2*(Z:ℝ)*δ := by
  rw [m.sizeR]
  linarith only [m.step]

lemma bound : (d:ℝ)-0.69+P ≤
    0.751*(d+δ*(L.card:ℝ)*(L.card+1)/2)+(L.card:ℝ)*δ*P*20/3 := by
  have hi := sum_le_sum (s:=L) fun i hi =>
    universal (m.localCost i hi) (mul_nonneg m.pd.le m.np)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    show δ*P/0.15=δ*P*20/3 by ring] at hi
  linarith only [m.coarse,m.cum _ (by rfl),hi]

lemma narrow : d ≤ 5 := by
  let b := (L.card:ℝ)*δ
  have z := m.zd_max
  have p := m.pd
  have nz : 0 ≤ (Z:ℝ)*δ := by positivity
  have nd : 0 ≤ (d:ℝ) := by positivity
  have u := m.ud
  have a : (d:ℝ)-0.69+P ≤ 0.751*(d+(1+d*(b+0.07525))/2)+b*P*20/3 := by
    unfold b
    linarith only [m.bound,m.grid,nz,mul_le_mul_of_nonneg_left z nd,
      mul_le_mul_of_nonneg_left u nd]
  rcases le_or_gt b 0.15 with small|large
  · have q : (d:ℝ)-0.69 ≤ 0.751*(d+(1+d*(b+0.07525))/2) := by
      linarith only [a,mul_le_mul_of_nonneg_right small m.np]
    by_contra! wide
    have w : (6:ℝ) ≤ d := by exact_mod_cast wide
    rcases le_or_gt b 0.11 with j|j
    · linarith only [w,q,mul_le_mul_of_nonneg_left j nd]
    have v : (7:ℝ) ≤ d := by
      by_contra! lt
      have e : d = 6 := by have : d < 7 := by exact_mod_cast lt
                           omega
      unfold b at j
      rw [m.sizeR,e] at j
      norm_num at j
      linarith only [j,z,u]
    linarith only [v,q,mul_le_mul_of_nonneg_left small nd]
  have bnd : b ≤ 0.294 := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_right m.load p.le,mul_nonneg p.le m.np,z,u]
  have price : δ*P ≤ 0.0733125-0.24999*b := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_right m.load p.le,z,u]
  have rel : b-0.069 ≤ δ*d := by unfold b; rw [m.sizeR]; linarith only [z]
  have cost : 0 ≤ 0.249-0.3755*(b+0.07525) := by linarith only [bnd]
  exfalso
  linarith only [mul_le_mul_of_nonneg_left a p.le,u,mul_le_mul_of_nonneg_right rel cost,
    mul_le_mul_of_nonneg_left price (sub_nonneg.mpr large.le),sq_nonneg (b-0.19057),bnd,large]

end ListData

lemma bend (r : Lens δ P u b) {q : ℝ} (pn : 0 ≤ δ*P)
    (pw : 0 < w) (pt : 0 < t) (nq : 0 ≤ q)
    (u1 : q*w ≤ 0.24999) (u2 : q*t ≤ A) (u3 : q*(1-u) ≤ A)
    (k : A ≤ 0.24999 ∨ w ≤ (0.75001-A)*(t+w)) :
    b ≤ 0.75001-q*(1-u)+δ*P/w := by
  rcases le_or_gt (1-u) w with x|x
  · exact clip r pn u1 pw x
  have y : w ≤ (0.75001-q*(1-u))*(1-u+w) := by
    rcases k with kt|kt
    · have q' := kt
      linarith only [mul_le_mul_of_nonneg_left (show q*(1-u) ≤ 0.24999 by linarith only [u3,q'])
        (show 0 ≤ 1-u+w by linarith),x,pw]
    rcases le_or_gt t (1-u) with m|m
    · have a : 0 ≤ 0.75001-A := le_of_not_gt fun v =>
        not_lt.mpr kt ((mul_nonpos_of_nonpos_of_nonneg v.le (by positivity)).trans_lt pw)
      linarith only [kt,mul_le_mul_of_nonneg_left m a,
        mul_le_mul_of_nonneg_right u3 (by linarith : 0 ≤ 1-u+w)]
    have j : w ≤ (0.75001-q*t)*(t+w) := by
      linarith only [kt,mul_le_mul_of_nonneg_right u2 (by positivity : 0 ≤ t+w)]
    have l : w ≤ (0.75001-q*w)*(w+w) := by
      linarith only [mul_le_mul_of_nonneg_left u1 pw.le,pw]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (x.trans m))
    linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr m.le),
      mul_le_mul_of_nonneg_left j (sub_nonneg.mpr x.le),
      mul_nonneg nq (mul_nonneg (sub_nonneg.mpr (x.trans m).le)
        (mul_nonneg (sub_nonneg.mpr x.le) (sub_nonneg.mpr m.le)))]
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos (sub_nonneg.mpr r.one) pw)
  linarith only [r.raw _ pw,y]


structure Discount (β M U c A : ℝ) : Prop where
  pb : 0 < β
  pm : 0 < M
  pc : 0 < c
  na : 0 ≤ A
  up : 0.00625*M ≤ U
  x : A+c*U ≤ 0.24999*β*M
  y : A+c*U ≤ 0.24999 ∨ 1 ≤ (0.75001-(A+c*U))*(β*M+1)

lemma save (r : Lens δ P u b) (pd : 0 < δ) (ud : δ ≤ 0.00625) (np : 0 ≤ P)
    (s : Discount β M U c A) (z : 1-u ≤ U)
    (j : δ*M ≤ F) (f : 1-u ≤ F) :
    b ≤ 0.75001-(c+A/F)*(1-u)+β*P := by
  have pb := s.pb
  have pm := s.pm
  have pc := s.pc
  have na := s.na
  have pt := mul_pos pd pm
  have pf := pt.trans_le j
  have small : δ*M ≤ U := (mul_le_mul_of_nonneg_right ud pm.le).trans s.up
  have bound {x : ℝ} (a : x ≤ U) (d : x ≤ F) : (c+A/F)*x ≤ A+c*U := by
    linarith only [mul_le_mul_of_nonneg_left d (div_nonneg na pf.le),
      div_mul_cancel₀ A pf.ne',mul_le_mul_of_nonneg_left a pc.le]
  have t := bound small j
  have w : (c+A/F)*(δ/β) ≤ 0.24999 := by
    rw [← mul_div_assoc,div_le_iff₀ pb]
    apply le_of_mul_le_mul_right _ pm
    linarith only [t,s.x]
  have k : A+c*U ≤ 0.24999 ∨ δ/β ≤ (0.75001-(A+c*U))*(δ*M+δ/β) := by
    rcases s.y with k|k
    · exact .inl k
    right
    field_simp
    linarith only [k]
  have a := bend r (mul_nonneg pd.le np) (div_pos pd pb) pt (by positivity) w t (bound z f) k
  rwa [show δ*P/(δ/β)=β*P by field_simp] at a

structure Tail (w c V T s y : ℝ) : Prop extends CoreLine w c T s y where
  high : V ≤ T ∨ (w ≤ c*T*(1-T+w) ∧ w ≤ c*V*(1-V+w))

lemma line (r : Lens δ P u b) (pn : 0 ≤ δ*P) {v : ℝ}
    (l : Tail w c v T s y) (sm : u ≤ v) : b ≤ c*u+δ*P/w := by
  rcases le_or_gt u T with h|h
  · exact center r pn l.toCoreLine h
  obtain ⟨a,d⟩ := l.high.resolve_left (not_le.mpr (h.trans_le sm))
  exact raw r l.pw l.pc h.le sm a d


variable {v : V → ℝ}

structure Rank (L S : Finset V) (e v : V → ℝ) (Z d : ℕ) (δ P : ℝ) (x : V) : Prop
    extends ListData L e v Z d δ P where
  sub : S ⊆ L
  card : S.card=d
  mem : x ∈ S
  least : ∀ i ∈ S, v x ≤ v i
  rest : ∀ i ∈ L\S, v i ≤ v x

lemma sort (m : ListData L e v Z d δ P) : ∃ S x, Rank L S e v Z d δ P x := by
  have h : (L.powersetCard d).Nonempty := by
    obtain ⟨S,s,t⟩ := L.exists_subset_card_eq (by rw [m.size]; omega : d ≤ L.card)
    exact ⟨S,mem_powersetCard.mpr ⟨s,t⟩⟩
  obtain ⟨S,u,maxi⟩ := (L.powersetCard d).exists_max_image (fun S => ∑ i ∈ S,v i) h
  obtain ⟨s,t⟩ := mem_powersetCard.mp u
  have e : S.Nonempty := card_pos.mp (t.symm ▸ m.zd)
  obtain ⟨x,hx,b⟩ := S.exists_min_image v e
  refine ⟨S,x,m,s,t,hx,b,?_⟩
  intro i hi
  obtain ⟨j,k⟩ := mem_sdiff.mp hi
  have n : i ∉ S.erase x := fun a => k (mem_erase.mp a).2
  have r := maxi (insert i (S.erase x)) (mem_powersetCard.mpr
    ⟨insert_subset j ((erase_subset ..).trans s),by rw [card_insert_of_notMem n,card_erase_add_one hx,t]⟩)
  rw [sum_insert n] at r
  linarith only [r,sum_erase_add _ v hx]

def pile (S : Finset V) (v : V → ℝ) := ∑ i ∈ S, (1-v i)
def depth (L : Finset V) (δ : ℝ) := δ*(L.card:ℝ)*(L.card+1)/2

namespace Rank
variable (m : Rank L S e v Z d δ P x)
include m

lemma outside : (L\S).card = Z := by
  have := card_sdiff_add_card_eq_card m.sub
  have := m.size
  have := m.card
  omega

lemma pile_eq : pile S v = (d:ℝ) - ∑ i ∈ S, v i := by
  rw [pile,sum_sub_distrib,sum_const,nsmul_eq_mul,m.card,mul_one]

lemma each (hi : i ∈ S) : 1-v i ≤ pile S v :=
  single_le_sum (f:=fun j => 1-v j)
    (fun j hj => sub_nonneg.mpr (m.localCost j (m.sub hj)).one) hi

lemma bottom : 0 ≤ 1-v x := sub_nonneg.mpr (m.localCost _ (m.sub m.mem)).one

lemma floor : (max (Z:ℝ) 3 - d*(d-1:ℝ)/2)*δ ≤ pile S v := by
  linarith only [m.few _ m.sub m.card,m.pile_eq]

lemma small (hi : i ∈ L\S) :
    v i ≤ d*(1-v x)+0.00625*(d+1:ℝ)*(d+2)/2 := by
  have a := sum_le_sum m.least
  rw [sum_const,nsmul_eq_mul,m.card] at a
  obtain ⟨j,k⟩ := mem_sdiff.mp hi
  have b := m.cum _ (insert_subset j m.sub)
  rw [sum_insert k,card_insert_of_notMem k,m.card,Nat.cast_add,Nat.cast_one] at b
  linarith only [a,b,mul_le_mul_of_nonneg_right m.ud (by positivity : 0 ≤ (d+1:ℝ)*(d+2))]

lemma height :
    depth L δ ≤ 0.5+0.069*((d:ℝ)-1)+0.00625*d*(d+1:ℝ)/2 := by
  have p : (1:ℝ) ≤ d := by exact_mod_cast m.zd
  rw [depth,m.sizeR]
  linarith only [m.step,mul_le_mul_of_nonneg_left m.zd_max (sub_nonneg.mpr p),
    mul_le_mul_of_nonneg_left m.ud (by positivity : 0 ≤ (d:ℝ)*(d+1:ℝ))]


lemma short_depth {N : ℝ} (nz : (Z:ℝ) ≤ N) :
    depth L δ ≤ 0.00625*(N+d)*(N+d+1:ℝ)/2 := by
  have := m.pd
  have j : (L.card:ℝ) ≤ N+d := by rw [m.sizeR]; linarith
  have n : 0 ≤ N := le_trans (by positivity) nz
  unfold depth
  gcongr
  exact m.ud

lemma deposit (r : Discount β M U c A)
    (top : 1-v x ≤ U)
    (low : A = 0 ∨ M*δ ≤ pile S v) :
    (∑ i ∈ S, e i) ≤ 0.75001*d-c*pile S v-A+d*β*P := by
  let F := max (δ*M) (pile S v)
  have h := sum_le_sum (s:=S) fun i hi => save (m.localCost _ (m.sub hi)) m.pd m.ud m.np r
    (by linarith only [top,m.least _ hi]) (le_max_left _ _) ((m.each hi).trans (le_max_right ..))
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,m.card] at h
  change _ ≤ _ - (c+A/F)*pile S v + _ at h
  have y : A/F*pile S v = A := by
    rcases low with a|b
    · simp [a]
    have p := mul_pos m.pd r.pm
    rw [mul_comm] at b
    rw [show F = pile S v by exact max_eq_right b]
    exact div_mul_cancel₀ _ (p.trans_le b).ne'
  linarith only [h,y]

lemma exclude {V₀ : ℝ} (r : Discount β M U c A) (a : Tail w c V₀ T s y)
    (top : 1-v x ≤ U)
    (low : A = 0 ∨ M*δ ≤ pile S v)
    (side : d*(1-v x)+0.00625*(d+1:ℝ)*(d+2)/2 ≤ V₀ ∨ v x ≤ V₀)
    (price : d*β*w+Z*δ ≤ w)
    (due : 0.69+c*depth L δ < 0.24999*d+A) : False := by
  have b (i : _) (hi : i ∈ L\S) : e i ≤ c*v i+δ*P/w := by
    apply line (m.localCost _ (mem_sdiff.mp hi).1) (mul_nonneg m.pd.le m.np) a
    rcases side with j|j
    · exact (m.small hi).trans j
    exact (m.rest _ hi).trans j
  have g := sum_le_sum b
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,m.outside] at g
  have k : d*β*P+Z*(δ*P/w) ≤ P := by
    apply le_of_mul_le_mul_left _ a.pw
    linarith only [mul_le_mul_of_nonneg_right price m.np,
      congrArg ((Z:ℝ)*·) (mul_div_cancel₀ (δ*P) a.pw.ne')]
  have v₁ : ∑ i ∈ L\S, v i ≤ depth L δ+pile S v := by
    unfold depth
    linarith only [m.pile_eq,sum_sdiff m.sub (f:=v),m.cum _ (by rfl)]
  linarith only [g,m.deposit r top low,m.coarse,sum_sdiff m.sub (f:=e),
    k,mul_le_mul_of_nonneg_left v₁ a.pc.le,due]


lemma distance (a : CoreLine w c 0.55 s y)
    (cup : c ≤ 0.5) (small : c*w ≤ 0.24999)
    (top : 0.45 ≤ 1-v x) (price : (L.card:ℝ)*δ ≤ w)
    (due : 0.69+c*(1+depth L δ) < 0.24999*((d:ℝ)-1)+1) : False := by
  have d₀ (i : _) (hi : i ∈ L) (v₀ : v i ≤ 0.55) :
      e i ≤ c*v i+δ*P/w := center (m.localCost i hi) (mul_nonneg m.pd.le m.np) a v₀
  have d₁ (i : _) (hi : i ∈ L) : e i ≤ c*v i+δ*P/w+(0.75001-c) := by
    rcases le_or_gt (v i) 0.55 with u|u
    · linarith only [d₀ _ hi u,cup]
    rcases le_or_gt (1-v i) w with b|b
    · linarith only [clip (m.localCost i hi) (mul_nonneg m.pd.le m.np) small a.pw b]
    have s := (m.localCost i hi).raw _ a.pw
    have j : e i-δ*P/w ≤ 0.5 := by
      apply le_of_mul_le_mul_left _ (by linarith only [a.pw,b] : 0 < 1-v i+w)
      linarith only [s,b]
    linarith only [j,mul_le_mul_of_nonneg_left (by linarith only [u] : 1-v i ≤ 0.45) a.pc.le,cup]
  let R := S.erase x
  have r : R ⊆ L := (erase_subset ..).trans m.sub
  have outside (i : _) (hi : i ∈ L\R) : e i ≤ c*v i+δ*P/w := by
    obtain ⟨j,k⟩ := mem_sdiff.mp hi
    apply d₀ _ j
    by_cases n : i=x
    · subst i; linarith only [top]
    have z := m.rest _ (mem_sdiff.mpr ⟨j,fun m => k (mem_erase.mpr ⟨n,m⟩)⟩)
    linarith only [top,z]
  have i : (R.card:ℝ)+1=d := by exact_mod_cast (card_erase_add_one m.mem).trans m.card
  have e₁ := sum_le_sum (s:=R) fun i hi => d₁ i (r hi)
  have e₂ := sum_le_sum outside
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at e₁
  have z := sum_sdiff r (f:=fun i => c*v i+δ*P/w)
  rw [sum_add_distrib (s:=L),← mul_sum,sum_const,nsmul_eq_mul] at z
  have k : (L.card:ℝ)*(δ*P/w) ≤ P := by
    rw [← mul_div_assoc,div_le_iff₀ a.pw]
    linarith only [mul_le_mul_of_nonneg_right price m.np]
  unfold depth at due
  linarith only [m.coarse,due,i,congrArg (c*·) i,k,e₁,e₂,z,sum_sdiff r (f:=e),
    mul_le_mul_of_nonneg_left (m.cum _ (by rfl)) a.pc.le]

end Rank
end Window

end Launch
end
end Packet617

/- Integer estimates for the first reduction. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Launch

variable {V W : Type} {X Y C J L S H : Finset V} {x y i : V} 
  {r a Z d K : ℕ} {δ P u k f c α β b F : ℝ} {g e : V → ℝ}
  {G : Web V} {D : Arcs V W} {N : SimpleGraph V}

namespace Window
open Climb
variable {p T U A B w s y M t h R D X : ℝ}

lemma slab1_1_0 : Discount 0.8487 3 0.07 0.181 0.4533163 ∧
    Tail 0.124 0.181 0.08875 0.0893 0.13627 0.28611 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_1_1 : Discount 0.6323 11.2 0.45 0.102 0.5133648 ∧
    Tail 0.051 0.102 0.46875 0.4698 0.05209 0.5162 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_4_0 : Discount 0.7093 4 0.07 0.193 0.4748242 ∧
    Tail 0.129 0.193 0.08875 0.0899 0.14331 0.30053 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_4_1 : Discount 0.4932 11.2 0.45 0.159 0.4964905 ∧
    Tail 0.074 0.159 0.46875 0.4694 0.07767 0.55458 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_7_0 : Discount 0.5351 7 0.13 0.188 0.509729 ∧
    Tail 0.121 0.188 0.14875 0.1488 0.13315 0.33656 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_7_1 : Discount 0.3459 20.8 0.45 0.193 0.523727 ∧
    Tail 0.086 0.193 0.46875 0.4692 0.09214 0.57562 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_10_0 : Discount 0.439 10 0.11 0.188 0.5394781 ∧
    Tail 0.123 0.188 0.12875 0.1292 0.13558 0.32256 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_10_1 : Discount 0.3365 17.6 0.31 0.195 0.5419001 ∧
    Tail 0.104 0.195 0.32875 0.3291 0.11321 0.47298 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_10_2 : Discount 0.2247 49.6 0.45 0.202 0.5595075 ∧
    Tail 0.089 0.202 0.46875 0.4692 0.09592 0.58086 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_1_0 : Discount 0.4273 2 0.024 0.192 0.2085267 ∧
    Tail 0.129 0.192 0.0855 0.0858 0.14323 0.29647 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_1_1 : Discount 0.3535 3.84 0.3 0.198 0.2374868 ∧
    Tail 0.064 0.198 0.6375 0.6378 0.06743 0.70712 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_1_2 : Discount 0.2395 48 0.45 0.124 0.4078997 ∧
    Tail 0.036 0.124 0.7 0.7002 0.03666 0.73115 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_4_0 : Discount 0.3511 3 0.086 0.218 0.2416406 ∧
    Tail 0.126 0.218 0.2095 0.2101 0.1416 0.40826 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_4_1 : Discount 0.2596 13.76 0.3 0.252 0.351191 ∧
    Tail 0.078 0.252 0.6375 0.6376 0.08468 0.72539 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_4_2 : Discount 0.171 48 0.45 0.209 0.3921869 ∧
    Tail 0.057 0.209 0.7 0.7 0.05986 0.75902 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_7_0 : Discount 0.2406 6 0.065 0.225 0.3241932 ∧
    Tail 0.133 0.225 0.1675 0.1686 0.15114 0.38671 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_7_1 : Discount 0.2025 10.4 0.2 0.276 0.3625307 ∧
    Tail 0.116 0.276 0.4375 0.4379 0.13309 0.59728 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_7_2 : Discount 0.1745 32 0.3 0.355 0.4451339 ∧
    Tail 0.106 0.355 0.6375 0.6228 0.12484 0.74082 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_7_3 : Discount 0.1479 48 0.45 0.352 0.4325095 ∧
    Tail 0.098 0.352 0.7 0.6591 0.11374 0.76374 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab3_1_0 : Discount 0.0047 3.04 0.019 0.088 0 ∧
    Tail 0.07 0.088 0.1195 0.1272 0.07178 0.19857 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab3_1_1 : Discount 0.0962 3.04 0.084 0.173 0.0577343 ∧
    Tail 0.097 0.173 0.3145 0.3157 0.104 0.44513 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab3_1_2 : Discount 0.1493 13.44 0.23 0.446 0.2780503 ∧
    Tail 0.125 0.446 0.7525 0.6374 0.161 0.76163 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab3_1_3 : Discount 0.1078 36.8 0.45 0.399 0.2893287 ∧
    Tail 0.102 0.399 0.77 0.691 0.1219 0.79089 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab4_1_0 : Discount 0.007 24 0.15 0.266 0 ∧
    Tail 0.071 0.266 0.69375 0.6948 0.07682 0.77038 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab4_1_1 : Discount 0.0959 24 0.45 0.503 0.1489225 ∧
    Tail 0.112 0.503 0.85 0.748 0.14469 0.83285 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab5_1_0 : Discount 0.0109 23.2 0.145 0.394 0 ∧
    Tail 0.073 0.394 0.85625 0.7994 0.08252 0.86166 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab5_1_1 : Discount 0.0733 23.2 0.45 0.502 0.0152255 ∧
    Tail 0.109 0.502 0.855 0.7575 0.13964 0.83898 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

namespace Rank
variable {v : V → ℝ} (m : Rank L S e v Z d δ P x)
include m

lemma early1_1 (k : d = 1) (_lz : 1 ≤ Z) (uz : Z ≤ 3) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have hi : (Z:ℝ) ≤ 3 := by exact_mod_cast uz
  have height : depth L δ ≤ 0.0625 := by
    have a := m.short_depth hi
    norm_num at a
    linarith only [a]
  have z : (Z:ℝ)*δ ≤ 0.01875 := by
    linarith only [mul_le_mul hi m.ud m.pd.le (by norm_num)]
  have low : 3*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_max_right (Z:ℝ) 3) m.pd.le]
  rcases le_total (1-v x) 0.07 with a0|l0
  · exact m.exclude slab1_1_0.1 slab1_1_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab1_1_1.1 slab1_1_1.2 last
    (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [last])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early1_4 (k : d = 1) (lz : 4 ≤ Z) (uz : Z ≤ 6) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have hi : (Z:ℝ) ≤ 6 := by exact_mod_cast uz
  have height : depth L δ ≤ 0.175 := by
    have a := m.short_depth hi
    norm_num at a
    linarith only [a]
  have z : (Z:ℝ)*δ ≤ 0.0375 := by
    linarith only [mul_le_mul hi m.ud m.pd.le (by norm_num)]
  have low : 4*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast lz : (4:ℝ) ≤ Z) (le_max_left _ 3)) m.pd.le]
  rcases le_total (1-v x) 0.07 with a0|l0
  · exact m.exclude slab1_4_0.1 slab1_4_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab1_4_1.1 slab1_4_1.2 last
    (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [last])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early1_7 (k : d = 1) (lz : 7 ≤ Z) (uz : Z ≤ 9) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have hi : (Z:ℝ) ≤ 9 := by exact_mod_cast uz
  have height : depth L δ ≤ 0.34375 := by
    have a := m.short_depth hi
    norm_num at a
    linarith only [a]
  have z : (Z:ℝ)*δ ≤ 0.05625 := by
    linarith only [mul_le_mul hi m.ud m.pd.le (by norm_num)]
  have low : 7*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast lz : (7:ℝ) ≤ Z) (le_max_left _ 3)) m.pd.le]
  rcases le_total (1-v x) 0.13 with a0|l0
  · exact m.exclude slab1_7_0.1 slab1_7_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab1_7_1.1 slab1_7_1.2 last
    (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [last])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early1_10 (k : d = 1) (lz : 10 ≤ Z) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have height : depth L δ ≤ 0.50625 := by
    have a := m.height
    norm_num at a
    linarith only [a]
  have z := m.zd_max
  have low : 10*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast lz : (10:ℝ) ≤ Z) (le_max_left _ 3)) m.pd.le]
  rcases le_total (1-v x) 0.11 with a0|l0
  · exact m.exclude slab1_10_0.1 slab1_10_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.31 with a1|l1
  · exact m.exclude slab1_10_1.1 slab1_10_1.2 a1
      (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [a1])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab1_10_2.1 slab1_10_2.2 last
    (by right; linarith only [m.ud,l1,m.each m.mem]) (by left; push_cast; linarith only [last])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early2_1 (k : d = 2) (_lz : 1 ≤ Z) (uz : Z ≤ 3) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have hi : (Z:ℝ) ≤ 3 := by exact_mod_cast uz
  have height : depth L δ ≤ 0.09375 := by
    have a := m.short_depth hi
    norm_num at a
    linarith only [a]
  have z : (Z:ℝ)*δ ≤ 0.01875 := by
    linarith only [mul_le_mul hi m.ud m.pd.le (by norm_num)]
  have low : 2*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_max_right (Z:ℝ) 3) m.pd.le]
  rcases le_total (1-v x) 0.024 with a0|l0
  · exact m.exclude slab2_1_0.1 slab2_1_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.3 with a1|l1
  · exact m.exclude slab2_1_1.1 slab2_1_1.2 a1
      (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [a1])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab2_1_2.1 slab2_1_2.2 last
    (by right; linarith only [m.ud,l1,m.each m.mem]) (by right; linarith only [l1])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early2_4 (k : d = 2) (lz : 4 ≤ Z) (uz : Z ≤ 6) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have hi : (Z:ℝ) ≤ 6 := by exact_mod_cast uz
  have height : depth L δ ≤ 0.225 := by
    have a := m.short_depth hi
    norm_num at a
    linarith only [a]
  have z : (Z:ℝ)*δ ≤ 0.0375 := by
    linarith only [mul_le_mul hi m.ud m.pd.le (by norm_num)]
  have low : 3*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast lz : (4:ℝ) ≤ Z) (le_max_left _ 3)) m.pd.le]
  rcases le_total (1-v x) 0.086 with a0|l0
  · exact m.exclude slab2_4_0.1 slab2_4_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.3 with a1|l1
  · exact m.exclude slab2_4_1.1 slab2_4_1.2 a1
      (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [a1])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab2_4_2.1 slab2_4_2.2 last
    (by right; linarith only [m.ud,l1,m.each m.mem]) (by right; linarith only [l1])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early2_7 (k : d = 2) (lz : 7 ≤ Z) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have height : depth L δ ≤ 0.58775 := by
    have a := m.height
    norm_num at a
    linarith only [a]
  have z := m.zd_max
  have low : 6*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast lz : (7:ℝ) ≤ Z) (le_max_left _ 3)) m.pd.le]
  rcases le_total (1-v x) 0.065 with a0|l0
  · exact m.exclude slab2_7_0.1 slab2_7_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.2 with a1|l1
  · exact m.exclude slab2_7_1.1 slab2_7_1.2 a1
      (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [a1])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.3 with a2|l2
  · exact m.exclude slab2_7_2.1 slab2_7_2.2 a2
      (by right; linarith only [m.ud,l1,m.each m.mem]) (by left; push_cast; linarith only [a2])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab2_7_3.1 slab2_7_3.2 last
    (by right; linarith only [m.ud,l2,m.each m.mem]) (by right; linarith only [l2])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early3_1 (k : d = 3) (_lz : 1 ≤ Z) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have height : depth L δ ≤ 0.6755 := by
    have a := m.height
    norm_num at a
    linarith only [a]
  have z := m.zd_max
  rcases le_total (1-v x) 0.019 with a0|l0
  · exact m.exclude slab3_1_0.1 slab3_1_0.2 a0
      (by left; rfl) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.084 with a1|l1
  · exact m.exclude slab3_1_1.1 slab3_1_1.2 a1
      (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [a1])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.23 with a2|l2
  · exact m.exclude slab3_1_2.1 slab3_1_2.2 a2
      (by right; linarith only [m.ud,l1,m.each m.mem]) (by left; push_cast; linarith only [a2])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab3_1_3.1 slab3_1_3.2 last
    (by right; linarith only [m.ud,l2,m.each m.mem]) (by right; linarith only [l2])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early4_1 (k : d = 4) (_lz : 1 ≤ Z) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have height : depth L δ ≤ 0.7695 := by
    have a := m.height
    norm_num at a
    linarith only [a]
  have z := m.zd_max
  rcases le_total (1-v x) 0.15 with a0|l0
  · exact m.exclude slab4_1_0.1 slab4_1_0.2 a0
      (by left; rfl) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab4_1_1.1 slab4_1_1.2 last
    (by right; linarith only [m.ud,l0,m.each m.mem]) (by right; linarith only [l0])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early5_1 (k : d = 5) (_lz : 1 ≤ Z) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have height : depth L δ ≤ 0.86975 := by
    have a := m.height
    norm_num at a
    linarith only [a]
  have z := m.zd_max
  rcases le_total (1-v x) 0.145 with a0|l0
  · exact m.exclude slab5_1_0.1 slab5_1_0.2 a0
      (by left; rfl) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab5_1_1.1 slab5_1_1.2 last
    (by right; linarith only [m.ud,l0,m.each m.mem]) (by right; linarith only [l0])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma far (big : 0.45 ≤ 1-v x) : False := by
  have z := m.zd_max
  have u := m.narrow
  have k := m.sizeR
  have h := m.height
  have f := m.ud
  by_cases j : d=1
  · subst d
    exact m.distance (w:=0.076) (c:=0.196) (s:=0.08083) (y:=0.63927)
      (by constructor <;> norm_num) (by norm_num) (by norm_num) big
      (by rw [k,Nat.cast_one]; linarith only [z,f])
      (by push_cast at h ⊢; linarith only [h])
  have l : 2 ≤ d := by have := m.zd; omega
  apply m.distance (w:=0.101) (c:=0.284) (s:=0.11413) (y:=0.67519)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) big
  · rw [k]
    have a : (d:ℝ) ≤ 5 := by exact_mod_cast u
    linarith only [z,mul_le_mul a f m.pd.le (by norm_num)]
  interval_cases d <;> push_cast at h ⊢ <;> linarith only [h]

theorem stop : False := by
  rcases le_total (1-v x) 0.45 with sm|lg
  · have k := m.narrow
    have h := m.zd
    have y := m.zp
    interval_cases d
    · by_cases u : Z ≤ 3
      · exact m.early1_1 rfl y u sm
      by_cases j : Z ≤ 6
      · exact m.early1_4 rfl (by omega) j sm
      by_cases a : Z ≤ 9
      · exact m.early1_7 rfl (by omega) a sm
      exact m.early1_10 rfl (by omega) sm
    · by_cases u : Z ≤ 3
      · exact m.early2_1 rfl y u sm
      by_cases j : Z ≤ 6
      · exact m.early2_4 rfl (by omega) j sm
      exact m.early2_7 rfl (by omega) sm
    · exact m.early3_1 rfl y sm
    · exact m.early4_1 rfl y sm
    exact m.early5_1 rfl y sm
  exact m.far lg

end Rank
end Window

namespace Initiate
open Local617 Window
section
variable (h : Launch.Open N Y C J δ P g D)
include h

lemma high (q : D.total ≤ δ*(Z+Climb.boost δ)) (n : (Y\C).card = Z+d) :
    (d:ℝ)-Climb.boost δ+P ≤ ∑ i ∈ Y\C, (1-g i) := by
  have p := h.book.value
  simp only [mul_zero,sum_const_zero,sub_zero,← mul_sum] at p
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,n,Nat.cast_add,mul_one]
  apply le_of_mul_le_mul_left _ h.pd
  linarith only [p,q]

lemma costly (pal : Palette N r) (rate : (r:ℝ)*δ=1) (ud : δ ≤ 0.00625)
    (n : C.card+d=r) (pd : 1 ≤ d) (size : Y.card=r+Z) (z : 1 ≤ Z)
    (gap : Z*(Z+3)<r) (f : Few N Y r 3) (g' : Few N Y r Z) :
    δ*(Z+Climb.boost δ) < D.total := by
  have m := h.book
  have l : (Y\C).card=Z+d := by
    have := card_sdiff_add_card_eq_card m.sub; omega
  have a : (Z:ℝ)*((Z:ℝ)+3)*δ ≤ 1 := by
    rw [← rate]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast gap.le) h.pd.le
  by_contra! q
  have y : ListData (Y\C) (fun i => 1-g i) (view N C δ) Z d δ P :=
    ⟨pd,z,l,h.pd,ud,a,h.positive,fun _ hi => h.point hi,
      fun _ s => sum_cap pal h.pd rate m.cl n s,
      fun _ s => sum_gap h.pd m.cl n m.sub s f g',high h q l⟩
  obtain ⟨S,x,h⟩ := Window.sort y
  exact h.stop
end

theorem seek [Fintype V] (M : Core N r X a) (rate : (r:ℝ)*δ=1) (pd : 0<δ)
    (ud : δ≤0.00625) (sub : Y⊆X) (size : Y.card=r+Z) (z : 1≤Z) (gap : Z*(Z+3)<r)
    (f : Few N X r 3) (g' : Few N X r Z) :
    ∃ (D : Arcs V (V×V)) (C : Finset V),
      D.Pattern (fromGraph N) Y C (fun _ => δ) δ ∧ D.total=δ*(Z+Climb.boost δ) := by
  obtain ⟨C,J,g,A,D,m⟩ := Desk.obtain_book (fromGraph N)
    (show Positive Y (fun _ => δ) from fun _ _ => pd)
    (show Nonneg Y (fun _ => 0) from fun _ _ => le_rfl) (show δ < 1 by linarith)
    (show (0.49998:ℝ)<1/2 by norm_num)
  have n := M.cl C (m.sub.trans sub)
    (fun i hi j hj ne => (m.cl i hi j hj).resolve_left ne)
  have nr : C.card ≤ r := by omega
  have h : Open N Y C J δ (A/δ) g D := by
    refine ⟨by rwa [mul_div_cancel₀ _ pd.ne'],pd,?_⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr nr) pd.le).trans_eq rate
  have q := costly h M.pal rate ud (Nat.add_sub_of_le nr) (by have := M.hr; omega)
    size z gap (fun S s => f S (s.trans sub)) (fun S s => g' S (s.trans sub))
  have pos : 0 < Climb.boost δ := by unfold Climb.boost; linarith only [ud]
  obtain ⟨E,v,t,-⟩ := (Arcs.Pattern.of_book m).thin (by linarith) (by positivity) q.le
  exact ⟨E,C,v,t⟩


theorem impossible [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 160 ≤ r) (ur : r ≤ 1000) : False := by
  have lo := M.lo
  have rp : (160:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.001 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤1000 by exact_mod_cast ur])
  have ud : δ ≤ 0.00625 := (div_le_iff₀ pr).mpr (by linarith)
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨h,size,L,en⟩ := initial M rate
  obtain ⟨x,hx,Z,loz,s,mi,gap,_,_,f,g⟩ := M.first (by omega)
  rw [← fromGraph_row K hx] at s
  let z : ℝ := Z*δ
  have pz : δ ≤ z := le_mul_of_one_le_left pd.le (by exact_mod_cast loz)
  have curve : z^2+3*δ*z ≤ δ := by
    have u : (Z:ℝ)*(Z+3:ℝ) ≤ r := by exact_mod_cast gap.le
    unfold z
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg δ),congrArg (· * δ) rate]
  have n : (∑ _i ∈ row (fromGraph K) X x, δ) = 1+z := by
    rw [sum_const,nsmul_eq_mul,s,Nat.cast_add,add_mul,rate]
  have min : ∀ i ∈ X, 1+z ≤ load (fromGraph K) X (fun _ => δ) i := by
    intro i hi
    rw [← row_sum,fromGraph_row K hi,sum_const,nsmul_eq_mul,block_card]
    have l := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (mi i hi)) pd.le
    rw [Nat.cast_add,add_mul,rate] at l
    exact l
  obtain ⟨D,C,v,k⟩ := seek M rate pd ud (row_sub _ _ _) s loz gap f g
  exact Climb.launch h ((Initial.density M.pal (by omega) rate).box X) (Sharp.Gap.one _)
    (by omega) ld ud en L size hx n min pz curve v (by unfold z; linarith only [k])

theorem oneSixty (r : ℕ) (hr : 160 ≤ r) (ur : r ≤ 1000) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible M hr ur

end Initiate

end Launch
end
end Packet617

end Bounty
