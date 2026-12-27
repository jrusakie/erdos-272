import Solution.LeafCertified
namespace Erdos272.Cross.Solver
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem LeafZp0 : Certified 0 960 999 0 62 50 78 :=
  leafCert (.time 69 70
(.leaf 5327291415067111874571143287873348300177822) (.leaf 5436181772481812182879423162255912174354846)) (by decide +kernel)

private theorem LeafZp1 : Certified 0 960 999 63 124 50 78 :=
  leafCert (.leaf 7805272220908017506721024594412380083387924259197052685742754115978624525107736001083412212875678) (by decide +kernel)

private theorem LeafZp2 : Certified 0 960 999 0 124 50 78 :=
  sideCert LeafZp0 LeafZp1

private theorem LeafZp3 : Certified 0 960 999 0 124 79 106 :=
  leafCert (.side
(.leaf 25671643087556575512979502088740168007372300660728655947666817374) (.leaf 59870)) (by decide +kernel)

private theorem LeafZp4 : Certified 0 960 999 0 124 50 106 :=
  sizeCert LeafZp2 LeafZp3

private theorem LeafZp5 : Certified 0 960 999 125 187 50 78 :=
  leafCert (.leaf 2365079352575727069997981397220497053291009516043911761104049032675736922254519775778477431652278061949644340654615124668231188830) (by decide +kernel)

private theorem LeafZp6 : Certified 0 960 999 188 249 50 78 :=
  leafCert (.time 69 70
(.leaf 95957249556227698957058245143046719228181031377843372609913082399492627981965043171668) (.leaf 98385585671509860309187545860151437758817547470168362348296420122936544579023358918996)) (by decide +kernel)

private theorem LeafZp7 : Certified 0 960 999 125 249 50 78 :=
  sideCert LeafZp5 LeafZp6

private theorem LeafZp8 : Certified 0 960 999 125 249 79 106 :=
  leafCert (.side
(.leaf 55902) (.leaf 8369720424225509114372391060919659340040255994532770260765020683754773980673016212841624794743347819612438072383784501641556)) (by decide +kernel)

private theorem LeafZp9 : Certified 0 960 999 125 249 50 106 :=
  sizeCert LeafZp7 LeafZp8

private theorem LeafZp10 : Certified 0 960 999 0 249 50 106 :=
  sideCert LeafZp4 LeafZp9

private theorem LeafZp11 : Certified 0 960 999 0 249 107 162 :=
  leafCert (.side
(.size
(.side
(.leaf 63902) (.leaf 59870)) (.leaf 63902)) (.size
(.side
(.leaf 55902) (.leaf 51860)) (.leaf 1006860811245024444756))) (by decide +kernel)

private theorem LeafZp12 : Certified 0 960 999 0 249 50 162 :=
  sizeCert LeafZp10 LeafZp11

private theorem LeafZp13 : Certified 0 960 999 250 312 50 78 :=
  leafCert (.time 69 70
(.leaf 1286817202633236933674880939651033958909801466403109184812350716308366557588) (.leaf 19239874432805377770271411311528694769457148115545269137839227284)) (by decide +kernel)

private theorem LeafZp14 : Certified 0 960 999 313 374 50 78 :=
  leafCert (.time 69 70
(.leaf 949454451329464648153183690633516074467126411727) (.leaf 256376687490459612504651814634623819935114142043341263)) (by decide +kernel)

private theorem LeafZp15 : Certified 0 960 999 250 374 50 78 :=
  sideCert LeafZp13 LeafZp14

private theorem LeafZp16 : Certified 0 960 999 250 374 79 106 :=
  leafCert (.side
(.leaf 2026195546818145709400360764774628791790232250412702265292348906105400553931847454192562069708671515910587890415707384575847039316) (.leaf 1210621922122167562224795212266733389652453509229290007185067782846702158220)) (by decide +kernel)

private theorem LeafZp17 : Certified 0 960 999 250 374 50 106 :=
  sizeCert LeafZp15 LeafZp16

private theorem LeafZp18 : Certified 0 960 999 375 498 50 106 :=
  leafCert (.leaf 37628320034098514772504909088130858050376466939130960142685928464375579702266692309149648458340792046501250397773626940688184458016807420231013752081568375305421975707976010) (by decide +kernel)

private theorem LeafZp19 : Certified 0 960 999 250 498 50 106 :=
  sideCert LeafZp17 LeafZp18

private theorem LeafZp20 : Certified 0 960 999 250 498 107 162 :=
  leafCert (.side
(.size
(.leaf 428991878396130649841806273953258588289020552069623071473624449121466292968826060576730601467920177467228428) (.leaf 47884)) (.leaf 39882)) (by decide +kernel)

private theorem LeafZp21 : Certified 0 960 999 250 498 50 162 :=
  sizeCert LeafZp19 LeafZp20

private theorem LeafZp22 : Certified 0 960 999 0 498 50 162 :=
  sideCert LeafZp12 LeafZp21

private theorem LeafZp23 : Certified 0 960 999 0 498 163 275 :=
  leafCert (.side
(.size
(.side
(.leaf 63902) (.leaf 55892)) (.side
(.leaf 63902) (.leaf 55892))) (.leaf 47882)) (by decide +kernel)

private theorem LeafZp24 : Certified 0 960 999 0 498 50 275 :=
  sizeCert LeafZp22 LeafZp23

private theorem LeafZp25 : Certified 0 960 999 499 996 50 275 :=
  leafCert (.size
(.leaf 286203756827521383317131771306769355254497284569135141551892280490497374003082107049051396579890500477649354) (.leaf 31944)) (by decide +kernel)

private theorem LeafZp26 : Certified 0 960 999 0 996 50 275 :=
  sideCert LeafZp24 LeafZp25

private theorem LeafZp27 : Certified 0 960 999 0 996 276 500 :=
  leafCert (.side
(.size
(.side
(.size
(.leaf 63892) (.leaf 63887)) (.leaf 47882)) (.leaf 63882)) (.leaf 31936)) (by decide +kernel)

private theorem LeafZp28 : Certified 0 960 999 0 996 50 500 :=
  sizeCert LeafZp26 LeafZp27

theorem clear0_960_999 : Clear 0 960 999 :=
  checked 50 (by decide +kernel) LeafZp28

private theorem LeafZp30 : Certified 3 960 999 0 124 50 106 :=
  leafCert (.size
(.side
(.time 69 70
(.leaf 4303351566566686) (.leaf 4391312496788766)) (.leaf 1335146069484489167848503445721527439713904362398)) (.side
(.leaf 1151156275934802740126) (.leaf 59870))) (by decide +kernel)

private theorem LeafZp31 : Certified 3 960 999 125 249 50 78 :=
  leafCert (.side
(.leaf 5887170414861399930385730503743604964806710567527034376745486168621982) (.time 69 70
(.leaf 16414154569384837598093959584520602516) (.leaf 64199584736713161384131489170324))) (by decide +kernel)

private theorem LeafZp32 : Certified 3 960 999 125 249 79 106 :=
  leafCert (.side
(.leaf 1007041087858946868126) (.leaf 1156517034259210649089012380813029527859714065300)) (by decide +kernel)

private theorem LeafZp33 : Certified 3 960 999 125 249 50 106 :=
  sizeCert LeafZp31 LeafZp32

private theorem LeafZp34 : Certified 3 960 999 0 249 50 106 :=
  sideCert LeafZp30 LeafZp33

private theorem LeafZp35 : Certified 3 960 999 0 249 107 162 :=
  leafCert (.side
(.leaf 373571599673580516499654954731102733126197487641035486) (.size
(.side
(.leaf 55902) (.leaf 51860)) (.leaf 55892))) (by decide +kernel)

private theorem LeafZp36 : Certified 3 960 999 0 249 50 162 :=
  sizeCert LeafZp34 LeafZp35

private theorem LeafZp37 : Certified 3 960 999 250 374 50 78 :=
  leafCert (.side
(.time 69 70
(.leaf 15124841161087746690270028752744088463) (.leaf 15541847508728548842535772298052371348)) (.leaf 4618157601556730022499223330292657864189567326483205768210417204593548)) (by decide +kernel)

private theorem LeafZp38 : Certified 3 960 999 250 374 79 106 :=
  leafCert (.side
(.leaf 279947842987370791935195492394069073265470708536574863) (.leaf 3013349544035594)) (by decide +kernel)

private theorem LeafZp39 : Certified 3 960 999 250 374 50 106 :=
  sizeCert LeafZp37 LeafZp38

private theorem LeafZp40 : Certified 3 960 999 375 498 50 106 :=
  leafCert (.leaf 889398805422072587029660456150072782779293631370) (by decide +kernel)

private theorem LeafZp41 : Certified 3 960 999 250 498 50 106 :=
  sideCert LeafZp39 LeafZp40

private theorem LeafZp42 : Certified 3 960 999 250 498 107 162 :=
  leafCert (.leaf 3290426373571466) (by decide +kernel)

private theorem LeafZp43 : Certified 3 960 999 250 498 50 162 :=
  sizeCert LeafZp41 LeafZp42

private theorem LeafZp44 : Certified 3 960 999 0 498 50 162 :=
  sideCert LeafZp36 LeafZp43

private theorem LeafZp45 : Certified 3 960 999 0 498 163 275 :=
  leafCert (.side
(.size
(.side
(.leaf 63902) (.leaf 55892)) (.leaf 63887)) (.leaf 47882)) (by decide +kernel)

private theorem LeafZp46 : Certified 3 960 999 0 498 50 275 :=
  sizeCert LeafZp44 LeafZp45

private theorem LeafZp47 : Certified 3 960 999 499 996 50 275 :=
  leafCert (.size
(.leaf 39544775391115654997861742937352) (.leaf 31944)) (by decide +kernel)

private theorem LeafZp48 : Certified 3 960 999 0 996 50 275 :=
  sideCert LeafZp46 LeafZp47

private theorem LeafZp49 : Certified 3 960 999 0 996 276 500 :=
  leafCert (.leaf 63880) (by decide +kernel)

private theorem LeafZp50 : Certified 3 960 999 0 996 50 500 :=
  sizeCert LeafZp48 LeafZp49

theorem clear3_960_999 : Clear 3 960 999 :=
  checked 50 (by decide +kernel) LeafZp50

private theorem LeafZp52 : Certified 4 960 999 0 124 50 106 :=
  leafCert (.size
(.side
(.time 69 70
(.leaf 4303351801448158) (.leaf 4391312865887966)) (.leaf 74115491752183960992262227756254)) (.side
(.leaf 1151156267138776827102) (.leaf 59870))) (by decide +kernel)

private theorem LeafZp53 : Certified 4 960 999 125 249 50 106 :=
  leafCert (.size
(.side
(.leaf 4755618700179049862126388873320248368432350) (.time 69 70
(.leaf 13259245268) (.leaf 13594789588))) (.side
(.leaf 55902) (.leaf 244901989572763422943085780))) (by decide +kernel)

private theorem LeafZp54 : Certified 4 960 999 0 249 50 106 :=
  sideCert LeafZp52 LeafZp53

private theorem LeafZp55 : Certified 4 960 999 0 249 107 162 :=
  leafCert (.side
(.size
(.leaf 79106862363795932044731117733086) (.leaf 63902)) (.size
(.side
(.leaf 55902) (.leaf 51860)) (.leaf 55892))) (by decide +kernel)

private theorem LeafZp56 : Certified 4 960 999 0 249 50 162 :=
  sizeCert LeafZp54 LeafZp55

private theorem LeafZp57 : Certified 4 960 999 250 498 50 162 :=
  leafCert (.size
(.side
(.size
(.side
(.leaf 346594924321616920323087609305047987793408306969156390907785617402239931368080084) (.leaf 977932862031951897831839328635854515400235549900)) (.side
(.leaf 226163657815480744511800532) (.leaf 43852))) (.leaf 188337539001108730422494922)) (.leaf 47882)) (by decide +kernel)

private theorem LeafZp58 : Certified 4 960 999 0 498 50 162 :=
  sideCert LeafZp56 LeafZp57

private theorem LeafZp59 : Certified 4 960 999 0 498 163 275 :=
  leafCert (.side
(.size
(.side
(.leaf 63902) (.leaf 55892)) (.side
(.leaf 63902) (.leaf 55892))) (.leaf 47882)) (by decide +kernel)

private theorem LeafZp60 : Certified 4 960 999 0 498 50 275 :=
  sizeCert LeafZp58 LeafZp59

private theorem LeafZp61 : Certified 4 960 999 499 996 50 275 :=
  leafCert (.leaf 186744991815032992786566764773995548962268337850549448) (by decide +kernel)

private theorem LeafZp62 : Certified 4 960 999 0 996 50 275 :=
  sideCert LeafZp60 LeafZp61

private theorem LeafZp63 : Certified 4 960 999 0 996 276 500 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafZp64 : Certified 4 960 999 0 996 50 500 :=
  sizeCert LeafZp62 LeafZp63

theorem clear4_960_999 : Clear 4 960 999 :=
  checked 50 (by decide +kernel) LeafZp64
end Erdos272.Cross.Solver
