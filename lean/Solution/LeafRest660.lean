import Solution.LeafCertified
namespace Erdos272.Cross.Solver
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem LeafMid660p136 : Certified 3 660 699 0 92 23 48 :=
  leafCert (.time 41 43
(.side
(.leaf 14091249586253922289231601004289983390) (.leaf 728034110132469630238)) (.side
(.leaf 14506633334936708499514040710627591070) (.leaf 2865190357435678))) (by decide +kernel)

private theorem LeafMid660p137 : Certified 3 660 699 93 184 23 48 :=
  leafCert (.time 41 43
(.side
(.leaf 12159715154878966411418256369820107678) (.leaf 769732909535895521322216883092216345899989730196)) (.side
(.leaf 12575099141247146865775948856311677854) (.leaf 3045188382682856440375119761842352094708628))) (by decide +kernel)

private theorem LeafMid660p138 : Certified 3 660 699 0 184 23 48 :=
  sideCert LeafMid660p136 LeafMid660p137

private theorem LeafMid660p139 : Certified 3 700 739 0 92 26 48 :=
  leafCert (.time 45 46
(.side
(.leaf 14922018272042839125043784319646565278) (.leaf 11265377758)) (.side
(.leaf 15337401069987675164154172903456768926) (.leaf 11600922078))) (by decide +kernel)

private theorem LeafMid660p140 : Certified 3 700 739 93 184 26 48 :=
  leafCert (.time 45 46
(.side
(.leaf 189036385037157369176916894) (.leaf 12031854832358098664366916779977474964)) (.side
(.leaf 744175011196965487902) (.leaf 12447238581040884874649356486315082644))) (by decide +kernel)

private theorem LeafMid660p141 : Certified 3 700 739 0 184 26 48 :=
  sideCert LeafMid660p139 LeafMid660p140

private theorem LeafMid660p142 : Certified 3 660 739 0 184 3 48 :=
  timeCert 23 26 (by decide +kernel) LeafMid660p138 LeafMid660p141

private theorem LeafMid660p143 : Certified 3 660 699 0 92 49 94 :=
  leafCert (.size
(.time 41 43
(.side
(.leaf 205054645229508983961158558) (.leaf 10594288926)) (.side
(.leaf 211099274327582129834689438) (.leaf 10929833246))) (.time 41 43
(.leaf 14091248160144276942461835988784644830) (.leaf 14506631908827063152744275695122252510))) (by decide +kernel)

private theorem LeafMid660p144 : Certified 3 660 699 93 184 49 71 :=
  leafCert (.time 41 43
(.side
(.leaf 12159715154878966411418256369820107678) (.leaf 11201087334992526243802037367302259604)) (.side
(.leaf 12575099141247146865775948856311677854) (.leaf 3045188382682856440375119761842352094708628))) (by decide +kernel)

private theorem LeafMid660p145 : Certified 3 660 699 93 184 72 94 :=
  leafCert (.time 41 43
(.side
(.leaf 37470) (.leaf 34516)) (.side
(.leaf 38750) (.leaf 35796))) (by decide +kernel)

private theorem LeafMid660p146 : Certified 3 660 699 93 184 49 94 :=
  sizeCert LeafMid660p144 LeafMid660p145

private theorem LeafMid660p147 : Certified 3 660 699 0 184 49 94 :=
  sideCert LeafMid660p143 LeafMid660p146

private theorem LeafMid660p148 : Certified 3 700 739 0 92 49 94 :=
  leafCert (.size
(.time 45 46
(.side
(.leaf 56922982299961188211361991623582) (.leaf 11265377758)) (.side
(.leaf 58507540110080286697401584452510) (.leaf 11600922078))) (.time 45 46
(.leaf 56922972326316258861643659215774) (.leaf 58507535576601545613514538222494))) (by decide +kernel)

private theorem LeafMid660p149 : Certified 3 700 739 93 184 49 71 :=
  leafCert (.time 45 46
(.side
(.leaf 49554759559357145971274880123806) (.leaf 3154078740097556748683399636220517922374548)) (.side
(.leaf 195081014135230515050447774) (.leaf 3262969097512257056991679510598683750040468))) (by decide +kernel)

private theorem LeafMid660p150 : Certified 3 700 739 93 184 72 94 :=
  leafCert (.time 45 46
(.side
(.leaf 40030) (.leaf 37076)) (.side
(.leaf 41310) (.leaf 38356))) (by decide +kernel)

private theorem LeafMid660p151 : Certified 3 700 739 93 184 49 94 :=
  sizeCert LeafMid660p149 LeafMid660p150

private theorem LeafMid660p152 : Certified 3 700 739 0 184 49 94 :=
  sideCert LeafMid660p148 LeafMid660p151

private theorem LeafMid660p153 : Certified 3 660 739 0 184 49 94 :=
  timeCert 23 26 (by decide +kernel) LeafMid660p147 LeafMid660p152

private theorem LeafMid660p154 : Certified 3 660 739 0 184 3 94 :=
  sizeCert LeafMid660p142 LeafMid660p153

private theorem LeafMid660p155 : Certified 3 660 699 185 368 23 48 :=
  leafCert (.side
(.time 41 43
(.leaf 48368652006044979923845142559689577802904268086719600394954) (.leaf 50330246298353317662543826754441973557936254163114611180234)) (.leaf 601094820496129527671025429047218235404601262986)) (by decide +kernel)

private theorem LeafMid660p156 : Certified 3 700 739 185 368 26 48 :=
  leafCert (.side
(.time 45 46
(.leaf 13707994613716049500820292174846000910577293657548427685855232714) (.side
(.leaf 11491855959070476590999745161738584980) (.leaf 153288070437573744783262604))) (.leaf 45230116852447216358009605986504279337529493581324219843466)) (by decide +kernel)

private theorem LeafMid660p157 : Certified 3 660 739 185 368 3 48 :=
  timeCert 23 26 (by decide +kernel) LeafMid660p155 LeafMid660p156

private theorem LeafMid660p158 : Certified 3 660 699 185 368 49 94 :=
  leafCert (.side
(.size
(.time 41 43
(.leaf 2684999494051845160767253773268147501532042) (.leaf 50330251910523886756289150536234906046371398127304724447946)) (.leaf 2256885443462026)) (.leaf 1852265265104138)) (by decide +kernel)

private theorem LeafMid660p159 : Certified 3 700 739 185 368 49 94 :=
  leafCert (.side
(.size
(.time 45 46
(.leaf 52291840590661655401242510949194369312964781474995801424586) (.side
(.leaf 789602873082431725291194112801944472873137341332) (.leaf 40181077496885325577674971677580))) (.leaf 11488610761154444707033137483797234570)) (.leaf 36536580198395667631754439033738)) (by decide +kernel)

private theorem LeafMid660p160 : Certified 3 660 739 185 368 49 94 :=
  timeCert 23 26 (by decide +kernel) LeafMid660p158 LeafMid660p159

private theorem LeafMid660p161 : Certified 3 660 739 185 368 3 94 :=
  sizeCert LeafMid660p157 LeafMid660p160

private theorem LeafMid660p162 : Certified 3 660 739 0 368 3 94 :=
  sideCert LeafMid660p154 LeafMid660p161

private theorem LeafMid660p163 : Certified 3 660 739 0 184 95 186 :=
  leafCert (.size
(.time 23 26
(.side
(.leaf 3071898442793886) (.size
(.leaf 47957807794497678249123743007444) (.leaf 38740))) (.side
(.leaf 3247820303238046) (.size
(.leaf 13402619776901647811529202795386241748) (.leaf 41300)))) (.time 23 26
(.side
(.leaf 44702) (.leaf 38735)) (.side
(.leaf 47262) (.leaf 41300)))) (by decide +kernel)

private theorem LeafMid660p164 : Certified 3 660 739 185 368 95 186 :=
  leafCert (.size
(.time 23 26
(.leaf 32842) (.leaf 35402)) (.leaf 35402)) (by decide +kernel)

private theorem LeafMid660p165 : Certified 3 660 739 0 368 95 186 :=
  sideCert LeafMid660p163 LeafMid660p164

private theorem LeafMid660p166 : Certified 3 660 739 0 368 3 186 :=
  sizeCert LeafMid660p162 LeafMid660p165

private theorem LeafMid660p167 : Certified 3 660 739 369 736 3 186 :=
  leafCert (.size
(.side
(.size
(.leaf 2488111729397085867912002224135678491882716639463136442476143445541770) (.leaf 111570705644501029949539594)) (.leaf 69263651336009710711542618366050179020360613833474952)) (.leaf 23624)) (by decide +kernel)

private theorem LeafMid660p168 : Certified 3 660 739 0 736 3 186 :=
  sideCert LeafMid660p166 LeafMid660p167

private theorem LeafMid660p169 : Certified 3 660 739 0 736 187 370 :=
  leafCert (.side
(.size
(.side
(.size
(.leaf 47244) (.leaf 47242)) (.leaf 35400)) (.leaf 0)) (.leaf 23624)) (by decide +kernel)

private theorem LeafMid660p170 : Certified 3 660 739 0 736 3 370 :=
  sizeCert LeafMid660p168 LeafMid660p169

theorem clear3_660_739 : Clear 3 660 739 :=
  checked 3 (by decide +kernel) LeafMid660p170

private theorem LeafMid660p172 : Certified 4 660 699 0 92 23 48 :=
  leafCert (.time 41 43
(.side
(.leaf 205054661370454028922127582) (.leaf 10594289374)) (.side
(.leaf 211099290468527174795658462) (.leaf 10929833694))) (by decide +kernel)

private theorem LeafMid660p173 : Certified 4 660 699 93 184 23 48 :=
  leafCert (.time 41 43
(.side
(.leaf 176947154511157974386869470) (.leaf 42728764784621862987617786660052)) (.side
(.leaf 698058115828285965534) (.leaf 169041894391945442230273236))) (by decide +kernel)

private theorem LeafMid660p174 : Certified 4 660 699 0 184 23 48 :=
  sideCert LeafMid660p172 LeafMid660p173

private theorem LeafMid660p175 : Certified 4 700 739 0 184 26 48 :=
  leafCert (.side
(.time 45 46
(.side
(.leaf 217143919566600320669189342) (.leaf 11265378526)) (.side
(.leaf 223188548664673466542720222) (.leaf 11600923358))) (.time 45 46
(.side
(.leaf 10493626078) (.leaf 175086523490018588103804116)) (.side
(.leaf 10829170910) (.leaf 181131152588091733977334996)))) (by decide +kernel)

private theorem LeafMid660p176 : Certified 4 660 739 0 184 3 48 :=
  timeCert 23 26 (by decide +kernel) LeafMid660p174 LeafMid660p175

private theorem LeafMid660p177 : Certified 4 660 699 0 92 49 94 :=
  leafCert (.size
(.time 41 43
(.side
(.leaf 782221385664518685918) (.leaf 40414)) (.side
(.leaf 211099308915271248505210078) (.leaf 41694))) (.time 41 43
(.side
(.leaf 43422) (.leaf 40414)) (.side
(.leaf 44702) (.leaf 41694)))) (by decide +kernel)

private theorem LeafMid660p178 : Certified 4 660 699 93 184 49 94 :=
  leafCert (.size
(.time 41 43
(.side
(.leaf 674999685736149026014) (.leaf 162997265293872296356742356)) (.side
(.leaf 2662880184370398) (.leaf 169041894391945442230273236))) (.time 41 43
(.side
(.leaf 37470) (.leaf 34516)) (.side
(.leaf 38750) (.leaf 35796)))) (by decide +kernel)

private theorem LeafMid660p179 : Certified 4 660 699 0 184 49 94 :=
  sideCert LeafMid660p177 LeafMid660p178

private theorem LeafMid660p180 : Certified 4 700 739 0 92 49 94 :=
  leafCert (.size
(.time 45 46
(.side
(.leaf 217143938013344394378740958) (.leaf 42974)) (.side
(.leaf 223188567111417540252271838) (.leaf 11600923358))) (.time 45 46
(.leaf 14922016845935913865979838238295589598) (.leaf 15337400594618700076262277944633197278))) (by decide +kernel)

private theorem LeafMid660p181 : Certified 4 700 739 93 184 49 94 :=
  leafCert (.size
(.time 45 46
(.side
(.leaf 10493626078) (.leaf 175086523490018588103804116)) (.side
(.leaf 10829170398) (.leaf 181131152588091733977334996))) (.time 45 46
(.side
(.leaf 40030) (.leaf 37076)) (.side
(.leaf 41310) (.leaf 38356)))) (by decide +kernel)

private theorem LeafMid660p182 : Certified 4 700 739 0 184 49 94 :=
  sideCert LeafMid660p180 LeafMid660p181

private theorem LeafMid660p183 : Certified 4 660 739 0 184 49 94 :=
  timeCert 23 26 (by decide +kernel) LeafMid660p179 LeafMid660p182

private theorem LeafMid660p184 : Certified 4 660 739 0 184 3 94 :=
  sizeCert LeafMid660p176 LeafMid660p183

private theorem LeafMid660p185 : Certified 4 660 699 185 368 23 48 :=
  leafCert (.side
(.time 41 43
(.leaf 703856572702941346882041654583060059570896897226) (.leaf 50330249665665935302178503934265211897403749375633785357002)) (.leaf 33367460951396152760832757335242)) (by decide +kernel)

private theorem LeafMid660p186 : Certified 4 700 739 185 368 26 48 :=
  leafCert (.side
(.time 45 46
(.leaf 52294908960748062518901667062447722442078263009495108027084) (.leaf 14223017181091068611858244014085230042486134333536916505566905036)) (.leaf 9577850033227051725142030486180725962)) (by decide +kernel)

private theorem LeafMid660p187 : Certified 4 660 739 185 368 3 48 :=
  timeCert 23 26 (by decide +kernel) LeafMid660p185 LeafMid660p186

private theorem LeafMid660p188 : Certified 4 660 699 185 368 49 94 :=
  leafCert (.side
(.size
(.time 41 43
(.leaf 10242461495814682423064601116962981066) (.leaf 2793890100696794679653958793533515719247050)) (.leaf 32842)) (.leaf 26954)) (by decide +kernel)

private theorem LeafMid660p189 : Certified 4 700 739 185 368 49 94 :=
  leafCert (.side
(.size
(.time 45 46
(.leaf 52291843957962855059335540449969141364680139490937667060426) (.leaf 3728479027296468745333256140681877477838515804682812638440438243525324)) (.leaf 637745908244078396618)) (.leaf 7736919754)) (by decide +kernel)

private theorem LeafMid660p190 : Certified 4 660 739 185 368 49 94 :=
  timeCert 23 26 (by decide +kernel) LeafMid660p188 LeafMid660p189

private theorem LeafMid660p191 : Certified 4 660 739 185 368 3 94 :=
  sizeCert LeafMid660p187 LeafMid660p190

private theorem LeafMid660p192 : Certified 4 660 739 0 368 3 94 :=
  sideCert LeafMid660p184 LeafMid660p191

private theorem LeafMid660p193 : Certified 4 660 739 0 368 95 186 :=
  leafCert (.side
(.size
(.time 23 26
(.side
(.leaf 211099272021712732274819806) (.size
(.leaf 2662192919872724) (.leaf 38740))) (.side
(.leaf 851396675940929504478) (.size
(.leaf 743994831340200527060) (.leaf 41300)))) (.time 23 26
(.side
(.leaf 44702) (.leaf 38735)) (.side
(.leaf 47262) (.leaf 41300)))) (.size
(.leaf 9280423114) (.leaf 35402))) (by decide +kernel)

private theorem LeafMid660p194 : Certified 4 660 739 0 368 3 186 :=
  sizeCert LeafMid660p192 LeafMid660p193

private theorem LeafMid660p195 : Certified 4 660 739 369 736 3 186 :=
  leafCert (.size
(.leaf 652188387449769945206140139721749624587393183952640302655450826547272877256) (.leaf 23624)) (by decide +kernel)

private theorem LeafMid660p196 : Certified 4 660 739 0 736 3 186 :=
  sideCert LeafMid660p194 LeafMid660p195

private theorem LeafMid660p197 : Certified 4 660 739 0 736 187 370 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafMid660p198 : Certified 4 660 739 0 736 3 370 :=
  sizeCert LeafMid660p196 LeafMid660p197

theorem clear4_660_739 : Clear 4 660 739 :=
  checked 3 (by decide +kernel) LeafMid660p198
end Erdos272.Cross.Solver
