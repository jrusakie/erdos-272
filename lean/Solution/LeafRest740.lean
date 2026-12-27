import Solution.LeafCertified
namespace Erdos272.Cross.Solver
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem LeafMid740p152 : Certified 3 740 779 0 102 30 53 :=
  leafCert (.side
(.time 48 50
(.leaf 15752784580985973831643599829162525598) (.leaf 61676666610650860201143342465950)) (.leaf 4896392683375718412290533703953308669150973012638546466033292222661342)) (by decide +kernel)

private theorem LeafMid740p153 : Certified 3 780 819 0 102 33 53 :=
  leafCert (.side
(.time 52 53
(.leaf 63261231674324876374957983531934) (.leaf 64845793111221433704885100479390)) (.leaf 75175071980841614116907333776635230995488016537765583258526)) (by decide +kernel)

private theorem LeafMid740p154 : Certified 3 740 819 0 102 3 53 :=
  timeCert 30 33 (by decide +kernel) LeafMid740p152 LeafMid740p153

private theorem LeafMid740p155 : Certified 3 740 779 103 204 30 53 :=
  leafCert (.side
(.time 48 50
(.leaf 13613558275269624848689035341523846046) (.leaf 204147957782340233860744094)) (.time 48 50
(.leaf 12551084518211581427219966412899484564) (.leaf 12966468266894367637502406119237092244))) (by decide +kernel)

private theorem LeafMid740p156 : Certified 3 780 819 103 204 33 53 :=
  leafCert (.side
(.leaf 331382717671923454643483012951930328405618187662263383623567858317793921552876254) (.time 52 53
(.leaf 13381852015577153847784845825574699924) (.leaf 13797235764260846759349525531434419092))) (by decide +kernel)

private theorem LeafMid740p157 : Certified 3 740 819 103 204 3 53 :=
  timeCert 30 33 (by decide +kernel) LeafMid740p155 LeafMid740p156

private theorem LeafMid740p158 : Certified 3 740 819 0 204 3 53 :=
  sideCert LeafMid740p154 LeafMid740p157

private theorem LeafMid740p159 : Certified 3 740 779 0 102 54 104 :=
  leafCert (.size
(.side
(.leaf 76352020699176687480546181669212365208535345250011622933214) (.leaf 15088170820778003437984709079654204318)) (.side
(.leaf 49822) (.leaf 46494))) (by decide +kernel)

private theorem LeafMid740p160 : Certified 3 780 819 0 102 54 104 :=
  leafCert (.size
(.side
(.leaf 80275209283793362957943550058717156718599317402801644503774) (.leaf 15918938318143575858549588492329419678)) (.side
(.leaf 52382) (.leaf 49054))) (by decide +kernel)

private theorem LeafMid740p161 : Certified 3 740 819 0 102 54 104 :=
  timeCert 30 33 (by decide +kernel) LeafMid740p159 LeafMid740p160

private theorem LeafMid740p162 : Certified 3 740 779 103 204 54 104 :=
  leafCert (.size
(.side
(.leaf 17366992276904654249873459299093533244808883044869510175703696094) (.time 48 50
(.leaf 12551084518211581427219966412899484564) (.leaf 3399082044280632442377029353571391034622868))) (.side
(.leaf 43230) (.leaf 10474226580))) (by decide +kernel)

private theorem LeafMid740p163 : Certified 3 780 819 103 204 54 104 :=
  leafCert (.size
(.side
(.leaf 267688746179219908155995660613030695267427784383267742) (.time 52 53
(.leaf 3507972401695332750685309227949556862288788) (.leaf 948138871124140506454502629273403237947833058196))) (.side
(.leaf 45790) (.leaf 2921677664027540))) (by decide +kernel)

private theorem LeafMid740p164 : Certified 3 740 819 103 204 54 104 :=
  timeCert 30 33 (by decide +kernel) LeafMid740p162 LeafMid740p163

private theorem LeafMid740p165 : Certified 3 740 819 0 204 54 104 :=
  sideCert LeafMid740p161 LeafMid740p164

private theorem LeafMid740p166 : Certified 3 740 819 0 204 3 104 :=
  sizeCert LeafMid740p158 LeafMid740p165

private theorem LeafMid740p167 : Certified 3 740 779 205 408 30 53 :=
  leafCert (.side
(.side
(.time 48 50
(.leaf 11490233360112460649016441322767909775) (.leaf 11905617108795246859298881029105517455)) (.leaf 3519328840950839269979735397414857115605766900410551236487070207181514)) (.leaf 2565220474741286320623277958660681426797450)) (by decide +kernel)

private theorem LeafMid740p168 : Certified 3 780 819 205 306 33 53 :=
  leafCert (.side
(.time 52 53
(.leaf 12321000857478033069581320735443125140) (.leaf 12738007205119741923129304280273519508)) (.leaf 260373239652376442543188185886069072875937371125668381381356254308471524035658444)) (by decide +kernel)

private theorem LeafMid740p169 : Certified 3 780 819 307 408 33 53 :=
  leafCert (.leaf 729547096506112304761224920055691640954174309258) (by decide +kernel)

private theorem LeafMid740p170 : Certified 3 780 819 205 408 33 53 :=
  sideCert LeafMid740p168 LeafMid740p169

private theorem LeafMid740p171 : Certified 3 740 819 205 408 3 53 :=
  timeCert 30 33 (by decide +kernel) LeafMid740p167 LeafMid740p170

private theorem LeafMid740p172 : Certified 3 740 779 205 408 54 104 :=
  leafCert (.side
(.size
(.side
(.time 48 50
(.leaf 11490233360112460649016441322767909775) (.leaf 11905617108795246859298881029105517455)) (.leaf 10844766188381520325170608719127905162)) (.leaf 9615967498)) (.leaf 2072167640990986)) (by decide +kernel)

private theorem LeafMid740p173 : Certified 3 780 819 205 306 54 104 :=
  leafCert (.size
(.side
(.time 52 53
(.leaf 3229876635706596833403924346722105320801167) (.leaf 229438337837728630846316858225678515409190861556155284)) (.leaf 802336598165438129854879912664425124164371219338)) (.leaf 48579256367085105862086073254794)) (by decide +kernel)

private theorem LeafMid740p174 : Certified 3 780 819 307 408 54 104 :=
  leafCert (.leaf 154487551488193700209099658) (by decide +kernel)

private theorem LeafMid740p175 : Certified 3 780 819 205 408 54 104 :=
  sideCert LeafMid740p173 LeafMid740p174

private theorem LeafMid740p176 : Certified 3 740 819 205 408 54 104 :=
  timeCert 30 33 (by decide +kernel) LeafMid740p172 LeafMid740p175

private theorem LeafMid740p177 : Certified 3 740 819 205 408 3 104 :=
  sizeCert LeafMid740p171 LeafMid740p176

private theorem LeafMid740p178 : Certified 3 740 819 0 408 3 104 :=
  sideCert LeafMid740p166 LeafMid740p177

private theorem LeafMid740p179 : Certified 3 740 819 0 408 105 206 :=
  leafCert (.side
(.size
(.side
(.time 30 33
(.leaf 13060539294) (.leaf 13731628318)) (.time 30 33
(.size
(.leaf 2970056175649684) (.leaf 43220)) (.size
(.leaf 824699292682214704020) (.leaf 45780)))) (.side
(.leaf 52382) (.leaf 45775))) (.size
(.leaf 185315152970824522383491978) (.leaf 39242))) (by decide +kernel)

private theorem LeafMid740p180 : Certified 3 740 819 0 408 3 206 :=
  sizeCert LeafMid740p178 LeafMid740p179

private theorem LeafMid740p181 : Certified 3 740 819 409 612 3 104 :=
  leafCert (.leaf 894928649005473602884507468771079170839120321956514502195159641261474447282353235929509404759055401674) (by decide +kernel)

private theorem LeafMid740p182 : Certified 3 740 819 613 816 3 104 :=
  leafCert (.leaf 292764815212798819170934618799073203676126381320) (by decide +kernel)

private theorem LeafMid740p183 : Certified 3 740 819 409 816 3 104 :=
  sideCert LeafMid740p181 LeafMid740p182

private theorem LeafMid740p184 : Certified 3 740 819 409 816 105 206 :=
  leafCert (.leaf 26184) (by decide +kernel)

private theorem LeafMid740p185 : Certified 3 740 819 409 816 3 206 :=
  sizeCert LeafMid740p183 LeafMid740p184

private theorem LeafMid740p186 : Certified 3 740 819 0 816 3 206 :=
  sideCert LeafMid740p180 LeafMid740p185

private theorem LeafMid740p187 : Certified 3 740 819 0 816 207 410 :=
  leafCert (.side
(.size
(.side
(.size
(.leaf 52364) (.leaf 52362)) (.leaf 39240)) (.leaf 0)) (.leaf 26184)) (by decide +kernel)

private theorem LeafMid740p188 : Certified 3 740 819 0 816 3 410 :=
  sizeCert LeafMid740p186 LeafMid740p187

theorem clear3_740_819 : Clear 3 740 819 :=
  checked 3 (by decide +kernel) LeafMid740p188

private theorem LeafMid740p190 : Certified 4 740 779 0 102 30 53 :=
  leafCert (.side
(.time 48 50
(.leaf 229233177762746612416251102) (.leaf 235277806860819758289781982)) (.leaf 71251887885970813798278744584394907391139195167319839474910)) (by decide +kernel)

private theorem LeafMid740p191 : Certified 4 780 819 0 102 33 53 :=
  leafCert (.side
(.time 52 53
(.leaf 241322454405636977872864478) (.leaf 247367083503710123746395358)) (.leaf 4173054540317754104134784010669828162979038)) (by decide +kernel)

private theorem LeafMid740p192 : Certified 4 740 819 0 102 3 53 :=
  timeCert 30 33 (by decide +kernel) LeafMid740p190 LeafMid740p191

private theorem LeafMid740p193 : Certified 4 740 779 103 204 30 53 :=
  leafCert (.side
(.leaf 1193450864387203839447445955196227296326171416701066100815447316387440624350) (.time 48 50
(.leaf 182642309862610020445717716) (.leaf 188686957407427240095909076))) (by decide +kernel)

private theorem LeafMid740p194 : Certified 4 780 819 103 204 33 53 :=
  leafCert (.side
(.leaf 70173011025201228041994468277281089725871602825302583543006) (.time 52 53
(.leaf 194731586505500385969439956) (.leaf 200776215603573531842970836))) (by decide +kernel)

private theorem LeafMid740p195 : Certified 4 740 819 103 204 3 53 :=
  timeCert 30 33 (by decide +kernel) LeafMid740p193 LeafMid740p194

private theorem LeafMid740p196 : Certified 4 740 819 0 204 3 53 :=
  sideCert LeafMid740p192 LeafMid740p195

private theorem LeafMid740p197 : Certified 4 740 819 0 102 54 104 :=
  leafCert (.time 30 33
(.size
(.side
(.leaf 291259857431305610971580531035714458271042254008746718) (.leaf 837561617885714449630)) (.side
(.leaf 49822) (.leaf 46494))) (.size
(.side
(.leaf 80275212651105980597578227238540395058066812615320818680542) (.leaf 883678478069988328670)) (.side
(.leaf 52382) (.leaf 49054)))) (by decide +kernel)

private theorem LeafMid740p198 : Certified 4 740 779 103 204 54 104 :=
  leafCert (.size
(.side
(.leaf 14028943687747450642898981407914722526) (.leaf 61232423001846157142078595882291582286043909886957654639316)) (.side
(.leaf 43230) (.leaf 39956))) (by decide +kernel)

private theorem LeafMid740p199 : Certified 4 780 819 103 204 54 104 :=
  leafCert (.size
(.side
(.leaf 216237225201889348788159710) (.leaf 17080154997639353302944130255455986195894226332391156101982192340)) (.side
(.leaf 45790) (.leaf 42516))) (by decide +kernel)

private theorem LeafMid740p200 : Certified 4 740 819 103 204 54 104 :=
  timeCert 30 33 (by decide +kernel) LeafMid740p198 LeafMid740p199

private theorem LeafMid740p201 : Certified 4 740 819 0 204 54 104 :=
  sideCert LeafMid740p197 LeafMid740p200

private theorem LeafMid740p202 : Certified 4 740 819 0 204 3 104 :=
  sizeCert LeafMid740p196 LeafMid740p201

private theorem LeafMid740p203 : Certified 4 740 779 205 408 30 53 :=
  leafCert (.side
(.side
(.time 48 50
(.leaf 167204893740036814163150031) (.leaf 173273153207340718118405332)) (.leaf 195361999804259773572186952452161112950850286959723724)) (.leaf 142398357855752821783660234)) (by decide +kernel)

private theorem LeafMid740p204 : Certified 4 780 819 205 408 33 53 :=
  leafCert (.side
(.side
(.time 52 53
(.leaf 684042913100711593172) (.leaf 2697377560397524)) (.leaf 14454418613380507159730833322667427166753720149118027976670184652)) (.leaf 40497993159828303914993363453130)) (by decide +kernel)

private theorem LeafMid740p205 : Certified 4 740 819 205 408 3 53 :=
  timeCert 30 33 (by decide +kernel) LeafMid740p203 LeafMid740p204

private theorem LeafMid740p206 : Certified 4 740 819 205 408 54 104 :=
  leafCert (.time 30 33
(.side
(.size
(.side
(.leaf 818147892271014602932493345755176940825206326479) (.leaf 2296468130498250)) (.leaf 36682)) (.leaf 30154)) (.side
(.size
(.side
(.leaf 60153555120559758184508784216893297426995836048356469114068) (.leaf 169910809680677719115826380)) (.leaf 706921198520489215178)) (.leaf 8575781066))) (by decide +kernel)

private theorem LeafMid740p207 : Certified 4 740 819 205 408 3 104 :=
  sizeCert LeafMid740p205 LeafMid740p206

private theorem LeafMid740p208 : Certified 4 740 819 0 408 3 104 :=
  sideCert LeafMid740p202 LeafMid740p207

private theorem LeafMid740p209 : Certified 4 740 819 0 408 105 206 :=
  leafCert (.side
(.size
(.side
(.time 30 33
(.leaf 13060539614) (.leaf 13731628254)) (.time 30 33
(.size
(.leaf 11329864916) (.leaf 43220)) (.size
(.leaf 3145978103203028) (.leaf 45780)))) (.side
(.leaf 52382) (.leaf 45780))) (.size
(.leaf 39242) (.leaf 39242))) (by decide +kernel)

private theorem LeafMid740p210 : Certified 4 740 819 0 408 3 206 :=
  sizeCert LeafMid740p208 LeafMid740p209

private theorem LeafMid740p211 : Certified 4 740 819 409 816 3 206 :=
  leafCert (.size
(.leaf 722862971000341417761729865816354340803008134525116946895689972713439364296) (.leaf 26184)) (by decide +kernel)

private theorem LeafMid740p212 : Certified 4 740 819 0 816 3 206 :=
  sideCert LeafMid740p210 LeafMid740p211

private theorem LeafMid740p213 : Certified 4 740 819 0 816 207 410 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafMid740p214 : Certified 4 740 819 0 816 3 410 :=
  sizeCert LeafMid740p212 LeafMid740p213

theorem clear4_740_819 : Clear 4 740 819 :=
  checked 3 (by decide +kernel) LeafMid740p214
end Erdos272.Cross.Solver
