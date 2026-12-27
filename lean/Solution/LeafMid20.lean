import Solution.LeafCertified
namespace Erdos272.Cross.Solver
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem LeafMid20p0 : Certified 0 20 24 0 13 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.side
(.leaf 425120055486157884514916185805422750) (.leaf 5581845793658460050030750)) (.side
(.leaf 1700933684666631637884978331806) (.leaf 22445982186909204702))) (.time 3 3
(.time 3 3
(.size
(.side
(.leaf 17654151496189608148) (.leaf 57999358951692)) (.leaf 1200804605419342454066711101578)) (.leaf 335552909917536874885500858842218634)) (.size
(.side
(.leaf 19959994505403302100) (.leaf 67345193107732)) (.leaf 356971295391207590685590769818927244)))) (.side
(.time 3 3
(.side
(.leaf 90022589497502) (.leaf 1172)) (.side
(.leaf 1374) (.leaf 1246))) (.time 3 3
(.leaf 271057162) (.leaf 19779832240888873098)))) (.size
(.side
(.side
(.time 3 3
(.leaf 25904746700729745630) (.leaf 1859389405232250505757478879390)) (.time 3 3
(.leaf 1621705522152367300291434381470) (.leaf 6488544770064246485024990))) (.time 3 3
(.size
(.leaf 380336482701847379700208522325131412) (.leaf 5511012332041416147206287)) (.size
(.side
(.leaf 85624593318174) (.leaf 76141302907156)) (.leaf 401105828592311718743005694724669588)))) (.side
(.side
(.leaf 7093005374019755732107422) (.leaf 6488542464212441144754334)) (.time 3 3
(.leaf 305135884) (.leaf 5813243786945073436950671))))) (.time 3 3
(.size
(.side
(.leaf 293365495466051877099964149639676040) (.leaf 169869704)) (.leaf 904)) (.size
(.side
(.leaf 87793123261910155486117234559560521351304) (.leaf 53326450262344)) (.leaf 1032)))) (.side
(.time 3 3
(.side
(.time 3 3
(.size
(.side
(.leaf 1310) (.leaf 1172)) (.leaf 1280)) (.size
(.leaf 24571662931605848212) (.leaf 1364))) (.leaf 1096)) (.side
(.size
(.side
(.leaf 1502) (.leaf 1364)) (.leaf 1492)) (.leaf 1226))) (.leaf 1024))) (by decide +kernel)

private theorem LeafMid20p1 : Certified 0 25 29 0 6 3 6 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.side
(.leaf 2017845730260779180944566780062) (.leaf 127776391591305576770450678072814102642846)) (.side
(.leaf 30516428321110622430) (.leaf 28210589709943439582))) (.time 3 3
(.time 3 3
(.size
(.side
(.leaf 1609325470072758716859111440532) (.leaf 80539349418260)) (.side
(.leaf 23418759019223843028) (.leaf 307233236))) (.size
(.side
(.leaf 1688553632587023054452655390868) (.leaf 84937395929364)) (.side
(.leaf 24571680523830690004) (.leaf 324010324)))) (.size
(.leaf 121481123019695430885873252983677815619732) (.leaf 1767781795101287392046199341204)))) (.side
(.time 3 3
(.side
(.leaf 427295006) (.leaf 7093005374019755732107422)) (.leaf 7999697432887718399443102)) (.time 3 3
(.time 3 3
(.size
(.leaf 6115472936005721516933263) (.leaf 1295)) (.size
(.leaf 6441316313396063181471892) (.leaf 356253967))) (.leaf 6743550074142729688842388)))) (.size
(.side
(.side
(.leaf 8604166107311352147607774) (.leaf 7999704350425542167101662)) (.time 3 3
(.size
(.side
(.leaf 7093007679871561072378078) (.leaf 24571698116050288916)) (.side
(.leaf 27057659409243570398) (.leaf 93733505728788))) (.leaf 34254060661465109276849613969726322507898683540))) (.side
(.leaf 2255530217803572193725198631070) (.time 3 3
(.size
(.leaf 1847010562078461536954330644628) (.leaf 391119060)) (.leaf 7348010678107035067744404))))) (by decide +kernel)

private theorem LeafMid20p2 : Certified 0 25 29 7 13 3 6 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 98852300835880238755053846737816654446730) (.leaf 104296777168161157729332547875160768118922)) (.leaf 4580708350695565234274570)) (.side
(.leaf 397211591093375689654152920605655176) (.leaf 968))) (.size
(.side
(.side
(.time 3 3
(.leaf 28545058576250947032454543992739341017103990927) (.leaf 116036542841318884890013452561220029644948)) (.leaf 5799078939304868157849804)) (.leaf 19779854231174381834)) (.side
(.side
(.leaf 1682363908777520744889176817807) (.leaf 1226)) (.leaf 1098)))) (by decide +kernel)

private theorem LeafMid20p3 : Certified 0 25 29 0 13 3 6 :=
  sideCert LeafMid20p1 LeafMid20p2

private theorem LeafMid20p4 : Certified 0 25 29 0 13 7 9 :=
  leafCert (.side
(.time 3 3
(.side
(.time 3 3
(.size
(.side
(.leaf 1630) (.leaf 1502)) (.leaf 1630)) (.leaf 1694)) (.time 3 3
(.size
(.leaf 24427547193774178444) (.leaf 1344)) (.leaf 1423))) (.side
(.leaf 1822) (.leaf 406585487))) (.time 3 3
(.leaf 1224) (.side
(.leaf 1352) (.leaf 1088)))) (by decide +kernel)

private theorem LeafMid20p5 : Certified 0 25 29 0 13 3 9 :=
  sizeCert LeafMid20p3 LeafMid20p4

private theorem LeafMid20p6 : Certified 0 20 29 0 13 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p0 LeafMid20p5

private theorem LeafMid20p7 : Certified 0 20 29 14 26 3 9 :=
  leafCert (.time 3 3
(.size
(.time 3 3
(.leaf 117440908) (.leaf 39582538137928)) (.leaf 576)) (.size
(.side
(.leaf 1109198241998066772479253152008) (.leaf 117440904)) (.leaf 896))) (by decide +kernel)

private theorem LeafMid20p8 : Certified 0 20 29 0 26 3 9 :=
  sideCert LeafMid20p6 LeafMid20p7

private theorem LeafMid20p9 : Certified 0 20 29 0 26 10 15 :=
  leafCert (.side
(.time 3 3
(.side
(.time 3 3
(.leaf 1344) (.size
(.side
(.leaf 1487) (.leaf 1216)) (.leaf 1472))) (.leaf 1024)) (.side
(.size
(.time 3 3
(.side
(.leaf 1684) (.leaf 1408)) (.side
(.leaf 1822) (.leaf 1536))) (.leaf 1792)) (.leaf 1344))) (.leaf 896)) (by decide +kernel)

private theorem LeafMid20p10 : Certified 0 20 29 0 26 3 15 :=
  sizeCert LeafMid20p8 LeafMid20p9

private theorem LeafMid20p11 : Certified 0 30 34 0 9 3 7 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.leaf 632812405197432772453151934663622814) (.leaf 2176303264217433322566169657566)) (.side
(.leaf 35128118737584521438) (.leaf 460849438))) (.size
(.side
(.leaf 2493216518737400480254932811998) (.leaf 32822293320590426398)) (.side
(.leaf 527958302) (.leaf 1822)))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 132370096453603159298769698055538447745172) (.leaf 137814635093525608853494205896432056008852)) (.leaf 121055706130882997372670509054593184039055)) (.side
(.leaf 2005466282644080404826831192212) (.leaf 97787936768271))) (.size
(.side
(.leaf 546490299088518616748459623760003220) (.leaf 126925599352055578022666218458615473242260)) (.side
(.leaf 115723721507092) (.leaf 102529581973780))))) (.side
(.time 3 3
(.side
(.leaf 1950) (.leaf 1758)) (.side
(.leaf 2014) (.leaf 1822))) (.time 3 3
(.side
(.leaf 29183357746148278420) (.leaf 1423)) (.side
(.leaf 1684) (.leaf 1487))))) (.size
(.side
(.size
(.side
(.leaf 695119967499850703995517890614263966) (.leaf 35128136329804120350)) (.side
(.leaf 38586883251405062366) (.leaf 1950))) (.size
(.side
(.leaf 40409055447223819793882641384989832466966511764) (.leaf 137814635093525608853494205896432056008852)) (.side
(.leaf 32642131056078618836) (.leaf 111325674995988)))) (.side
(.side
(.leaf 561512734) (.leaf 1950)) (.side
(.leaf 475005204) (.leaf 1615))))) (by decide +kernel)

private theorem LeafMid20p12 : Certified 0 30 34 10 18 3 7 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.leaf 1517718464407011262267759526154) (.size
(.leaf 28723453053307036876600628045515239305959702664) (.leaf 1594471341860845647554297200840))) (.leaf 19779858629220892938)) (.leaf 23202585412471095560)) (.size
(.side
(.size
(.leaf 30195291517516148954735430217738881006700069002) (.leaf 1676175393898449740371388268746)) (.leaf 79989692170636)) (.leaf 92908835307784))) (.leaf 18446810731755602250)) (.leaf 1673697690981624753201447174280)) (.size
(.side
(.size
(.side
(.time 3 3
(.leaf 31622539210222108915021878701452713736626765962) (.size
(.side
(.leaf 7022170759490003349012687) (.leaf 6403546460806997282390284)) (.leaf 126074890189555315832123815332358111363210))) (.leaf 1594470737397935844637756358920)) (.leaf 1832154016011450469479266386056)) (.leaf 20752662537062318410)) (.leaf 1832154620475513198298458488968))) (by decide +kernel)

private theorem LeafMid20p13 : Certified 0 30 34 0 18 3 7 :=
  sideCert LeafMid20p11 LeafMid20p12

private theorem LeafMid20p14 : Certified 0 30 34 0 18 8 11 :=
  leafCert (.side
(.time 3 3
(.side
(.size
(.time 3 3
(.leaf 35128101145357058206) (.leaf 2014)) (.leaf 2004)) (.size
(.time 3 3
(.leaf 29003204277743648906) (.leaf 1676)) (.leaf 1672))) (.side
(.size
(.leaf 38586865659185463454) (.leaf 2142)) (.size
(.leaf 1807) (.leaf 1802)))) (.time 3 3
(.leaf 1352) (.leaf 1480))) (by decide +kernel)

private theorem LeafMid20p15 : Certified 0 30 34 0 18 3 11 :=
  sizeCert LeafMid20p13 LeafMid20p14

private theorem LeafMid20p16 : Certified 0 35 37 0 9 3 7 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 193110606040284218684911194108117927854238) (.leaf 37433970542924792094)) (.side
(.leaf 10719785138715448596496606) (.leaf 544735582))) (.size
(.side
(.leaf 11022016593619105890173150) (.leaf 38586900843624661278)) (.leaf 2889354913454777087158962880670))) (.time 3 3
(.size
(.side
(.leaf 43263529054564256615937551667913947106566471828) (.leaf 148703712373528964892435812986623617925332)) (.side
(.leaf 9161404019223793383768276) (.leaf 8254709654512821502738708))) (.size
(.side
(.leaf 2493215309811580865625758105822) (.leaf 8556945721111293333602580)) (.side
(.leaf 138401151451422) (.leaf 475005268))))) (.side
(.time 3 3
(.side
(.leaf 40892726260618756318) (.leaf 2078)) (.leaf 42045638969132581086)) (.time 3 3
(.side
(.leaf 133315907551508) (.leaf 120121768018196)) (.side
(.leaf 527958302) (.leaf 1812))))) (by decide +kernel)

private theorem LeafMid20p17 : Certified 0 38 39 0 9 3 7 :=
  leafCert (.size
(.side
(.size
(.side
(.leaf 11626478350504915870679262) (.leaf 40892735056745333022)) (.leaf 798966063126872283941881499679719582)) (.size
(.side
(.leaf 2651671634840109540812846006494) (.leaf 2401608908607590288048260120788)) (.side
(.leaf 38586883251405062366) (.leaf 508559700)))) (.side
(.leaf 3047811842946215569660638134430) (.side
(.leaf 561512734) (.leaf 1940)))) (by decide +kernel)

private theorem LeafMid20p18 : Certified 0 35 39 0 9 3 7 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p16 LeafMid20p17

private theorem LeafMid20p19 : Certified 0 35 39 10 18 3 7 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.leaf 34521630811655051609230382257119569482041262220) (.size
(.leaf 36015780995169352109791932544107947580150513807) (.leaf 35948883948878882304532246154827121120259342476))) (.leaf 1755402649718349371391097700618)) (.side
(.leaf 136963925931025346662951802770174694129802) (.leaf 97444371628362))) (.size
(.side
(.leaf 37443028687875311990850218513557442716533260431) (.leaf 1837106701755953464208188768460)) (.leaf 543245101172486732781851945818652810))) (.leaf 115015733384931123934221907703337012166856)) (.side
(.time 3 3
(.leaf 28967192935507427528) (.leaf 30120114440112177416)) (.leaf 1352))) (.size
(.side
(.size
(.side
(.time 3 3
(.size
(.leaf 38870281825099142606923919897000656761207390351) (.leaf 148278316253745508589050991771119957835919)) (.leaf 586406233455710789537729664392102095)) (.leaf 523125745604085639527911713357693132)) (.side
(.leaf 8533329186929794424242383) (.leaf 110775917084940))) (.leaf 480288657743791919343415867855601864)) (.side
(.leaf 2230771322570174641489727455370) (.leaf 1480)))) (by decide +kernel)

private theorem LeafMid20p20 : Certified 0 35 39 0 18 3 7 :=
  sideCert LeafMid20p18 LeafMid20p19

private theorem LeafMid20p21 : Certified 0 35 39 0 18 8 11 :=
  leafCert (.side
(.time 3 3
(.side
(.size
(.leaf 42045630173006004382) (.leaf 2334)) (.size
(.time 3 3
(.leaf 132972258525327) (.leaf 2004)) (.leaf 1999))) (.side
(.leaf 645398750) (.size
(.leaf 38406720986893254804) (.leaf 2132)))) (.time 3 3
(.leaf 1672) (.leaf 1800))) (by decide +kernel)

private theorem LeafMid20p22 : Certified 0 35 39 0 18 3 11 :=
  sizeCert LeafMid20p20 LeafMid20p21

private theorem LeafMid20p23 : Certified 0 30 39 0 18 3 11 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p15 LeafMid20p22

private theorem LeafMid20p24 : Certified 0 30 39 19 36 3 11 :=
  leafCert (.time 3 3
(.size
(.leaf 1109198241998066776877299663112) (.leaf 896)) (.size
(.leaf 397211828779072163022590333044130056) (.leaf 1216))) (by decide +kernel)

private theorem LeafMid20p25 : Certified 0 30 39 0 36 3 11 :=
  sideCert LeafMid20p23 LeafMid20p24

private theorem LeafMid20p26 : Certified 0 30 39 0 36 12 20 :=
  leafCert (.side
(.time 3 3
(.side
(.size
(.time 3 3
(.side
(.leaf 1999) (.leaf 1664)) (.side
(.leaf 2132) (.leaf 1792))) (.leaf 2112)) (.leaf 1472)) (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 2334) (.leaf 1994)) (.leaf 2312)) (.size
(.side
(.leaf 2462) (.leaf 2127)) (.leaf 2442))) (.leaf 1792)) (.leaf 2432))) (.leaf 1216)) (by decide +kernel)

private theorem LeafMid20p27 : Certified 0 30 39 0 36 3 20 :=
  sizeCert LeafMid20p25 LeafMid20p26

private theorem LeafMid20p28 : Certified 0 20 39 0 36 3 20 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p10 LeafMid20p27

theorem clear0_20_39 : Clear 0 20 39 :=
  checked 3 (by decide +kernel) LeafMid20p28

private theorem LeafMid20p30 : Certified 2 20 24 0 13 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.side
(.time 3 3
(.leaf 5742417603155885087523038) (.leaf 23202576891261223134)) (.leaf 5477960288284150638575828)) (.side
(.leaf 6384655013284123504017630) (.leaf 22175756725976563924))) (.time 3 3
(.leaf 4873497342447557992775880) (.leaf 19743812102559629512))) (.side
(.time 3 3
(.side
(.leaf 88510807408990) (.leaf 304611668)) (.side
(.leaf 92908891406686) (.leaf 321388884))) (.time 3 3
(.leaf 270532936) (.leaf 287310152)))) (.size
(.side
(.side
(.time 3 3
(.leaf 97581779648862) (.size
(.leaf 26877533016368349470) (.leaf 103216779362654))) (.time 3 3
(.leaf 88510839652687) (.size
(.side
(.leaf 93183733137758) (.leaf 23328695822803009876)) (.leaf 24481599735190257876)))) (.time 3 3
(.leaf 79714813215048) (.leaf 5780189401315520660635850))) (.side
(.side
(.time 3 3
(.leaf 373031262) (.leaf 103216779362654)) (.leaf 24355498120988065999)) (.leaf 84112759062856)))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 15132126084132241608) (.leaf 62122560061768)) (.leaf 11673361570311700680)) (.leaf 16285047588739088584)) (.leaf 4873495036604548779081928))) (.side
(.time 3 3
(.side
(.time 3 3
(.leaf 1288) (.leaf 354419016)) (.leaf 287310152)) (.side
(.leaf 387973448) (.leaf 1224))) (.time 3 3
(.leaf 904) (.leaf 1032)))) (by decide +kernel)

private theorem LeafMid20p31 : Certified 2 25 29 0 13 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.side
(.time 3 3
(.leaf 27814281051666645342) (.leaf 29363520010676863326)) (.time 3 3
(.leaf 25508446288786227540) (.leaf 7022172002483844101963998))) (.side
(.leaf 30120133544168128862) (.leaf 27814307096345706836))) (.time 3 3
(.time 3 3
(.leaf 88510805573960) (.leaf 6384652311122835247464650)) (.leaf 97306898596168))) (.side
(.time 3 3
(.side
(.leaf 111325677617502) (.leaf 101704946155796)) (.leaf 114899085164884)) (.leaf 25508419625593864392))) (.size
(.side
(.side
(.leaf 32822284524497404254) (.leaf 30246224850444091742)) (.leaf 7291346675833944567972047)) (.side
(.leaf 32552050267438186708) (.leaf 106102991618314)))) (.time 3 3
(.size
(.leaf 5780189401315520660111560) (.leaf 84112792617288)) (.leaf 6384652311122835247464648))) (.side
(.time 3 3
(.leaf 114899051086024) (.leaf 471859464)) (.leaf 24355498120987017416))) (by decide +kernel)

private theorem LeafMid20p32 : Certified 2 20 29 0 13 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p30 LeafMid20p31

private theorem LeafMid20p33 : Certified 2 20 29 14 26 3 9 :=
  leafCert (.time 3 3
(.size
(.time 3 3
(.size
(.leaf 31336167375048) (.leaf 119537992)) (.leaf 10520440065704853704)) (.time 3 3
(.leaf 456) (.leaf 584))) (.size
(.side
(.leaf 4269032126797234191728840) (.leaf 31336167375048)) (.leaf 236978504))) (by decide +kernel)

private theorem LeafMid20p34 : Certified 2 20 29 0 26 3 9 :=
  sideCert LeafMid20p32 LeafMid20p33

private theorem LeafMid20p35 : Certified 2 20 29 0 26 10 15 :=
  leafCert (.side
(.time 3 3
(.side
(.time 3 3
(.leaf 1352) (.leaf 1480)) (.leaf 1032)) (.side
(.leaf 471859464) (.leaf 1352))) (.time 3 3
(.leaf 584) (.leaf 904))) (by decide +kernel)

private theorem LeafMid20p36 : Certified 2 20 29 0 26 3 15 :=
  sizeCert LeafMid20p34 LeafMid20p35

private theorem LeafMid20p37 : Certified 2 30 34 0 18 3 11 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.leaf 33795062044009431390) (.leaf 33795062044009431390)) (.leaf 34803868360540422494)) (.leaf 31399146355050938718)) (.side
(.leaf 134003104940382) (.leaf 120121768018260))) (.size
(.side
(.leaf 36281049038317945182) (.leaf 32642139852205195614)) (.leaf 9425856542264493515735252))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 7291346675833807129018572) (.leaf 28967210527727026508)) (.leaf 25508437217813463368)) (.leaf 110501038129480)) (.leaf 7895809585641121715847368))) (.side
(.time 3 3
(.side
(.leaf 511181150) (.leaf 458228052)) (.leaf 137370356678996)) (.leaf 30120105644021252296))) (.size
(.side
(.size
(.side
(.leaf 38406748062436819294) (.leaf 34857910868871479646)) (.side
(.leaf 147197244473694) (.leaf 133315907551582))) (.leaf 8500272495448436303200456)) (.side
(.side
(.leaf 146510083260766) (.leaf 508559700)) (.leaf 471859528)))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 23202594208599769416) (.leaf 24355524509299638600)) (.leaf 18590908190172381512)) (.leaf 92908852085064)) (.leaf 26661358722420310344))) (.side
(.time 3 3
(.side
(.size
(.leaf 524026132) (.leaf 2004)) (.leaf 438305096)) (.leaf 555745608)) (.time 3 3
(.leaf 1352) (.leaf 1480)))) (by decide +kernel)

private theorem LeafMid20p38 : Certified 2 35 39 0 18 3 11 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.leaf 39559678363136688478) (.leaf 10615904605324954689864030)) (.leaf 9709207754626301302931806)) (.side
(.leaf 40892735056745333086) (.leaf 37163753878085173598))) (.leaf 10918135735968751615476062)) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 33578896683595202895) (.leaf 34767838532725375316)) (.leaf 31273044740848222540)) (.leaf 34731809254668239176)) (.leaf 35884730759275086154))) (.side
(.time 3 3
(.side
(.leaf 155993337495902) (.leaf 142112000573790)) (.leaf 159360622788958)) (.leaf 136889317196104))) (.size
(.side
(.size
(.side
(.leaf 11522612805093981853057374) (.leaf 40892735056745333086)) (.side
(.leaf 169187477029214) (.leaf 155993371050334))) (.size
(.side
(.leaf 38316675382692020564) (.leaf 34767838326566945103)) (.leaf 38190573905928257871))) (.side
(.leaf 44171354898276286814) (.leaf 145685410742604)))) (.time 3 3
(.leaf 30120123236240851208) (.leaf 32425966245454545224))) (.side
(.time 3 3
(.leaf 158879549751560) (.leaf 167675642773832)) (.leaf 471859528))) (by decide +kernel)

private theorem LeafMid20p39 : Certified 2 30 39 0 18 3 11 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p37 LeafMid20p38

private theorem LeafMid20p40 : Certified 2 30 39 19 36 3 11 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 13979222171744993608) (.leaf 62122560061768)) (.time 3 3
(.leaf 328) (.leaf 119537992))) (.leaf 236978504)) (.size
(.side
(.leaf 22049672703992922440) (.leaf 44530340462920)) (.leaf 1224))) (by decide +kernel)

private theorem LeafMid20p41 : Certified 2 30 39 0 36 3 11 :=
  sideCert LeafMid20p39 LeafMid20p40

private theorem LeafMid20p42 : Certified 2 30 39 0 36 12 20 :=
  leafCert (.side
(.time 3 3
(.side
(.size
(.leaf 2120) (.leaf 2112)) (.leaf 1480)) (.leaf 639631688)) (.leaf 320864584)) (by decide +kernel)

private theorem LeafMid20p43 : Certified 2 30 39 0 36 3 20 :=
  sizeCert LeafMid20p41 LeafMid20p42

private theorem LeafMid20p44 : Certified 2 20 39 0 36 3 20 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p36 LeafMid20p43

theorem clear2_20_39 : Clear 2 20 39 :=
  checked 3 (by decide +kernel) LeafMid20p44

private theorem LeafMid20p46 : Certified 3 20 24 0 13 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.side
(.time 3 3
(.leaf 326632158) (.leaf 343409182)) (.leaf 80539419148638)) (.side
(.leaf 360186590) (.leaf 326632350))) (.time 3 3
(.time 3 3
(.leaf 66658079605066) (.leaf 71056126116170)) (.size
(.leaf 75591561773388) (.leaf 75454172627276)))) (.side
(.time 3 3
(.side
(.leaf 343409374) (.leaf 1172)) (.side
(.leaf 1374) (.leaf 1246))) (.time 3 3
(.leaf 270533320) (.leaf 287834826)))) (.size
(.side
(.side
(.time 3 3
(.leaf 376963998) (.leaf 393740830)) (.time 3 3
(.leaf 340787934) (.leaf 94420753449310))) (.time 3 3
(.leaf 304611852) (.size
(.side
(.leaf 324010708) (.leaf 289145556)) (.leaf 84387705913679)))) (.side
(.side
(.leaf 393741022) (.time 3 3
(.leaf 1310) (.leaf 357565150))) (.leaf 84250265649482)))) (.time 3 3
(.size
(.leaf 62122593616200) (.leaf 236978888)) (.size
(.leaf 70918686638408) (.leaf 270533320)))) (.side
(.time 3 3
(.side
(.time 3 3
(.leaf 337641792) (.leaf 356254016)) (.leaf 1096)) (.side
(.size
(.side
(.leaf 1502) (.leaf 1364)) (.leaf 1492)) (.leaf 1224))) (.leaf 1032))) (by decide +kernel)

private theorem LeafMid20p47 : Certified 3 25 29 0 13 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.side
(.leaf 427295262) (.leaf 103216846471518)) (.side
(.leaf 444072670) (.leaf 410518238))) (.time 3 3
(.time 3 3
(.size
(.side
(.leaf 89335509549396) (.leaf 1172)) (.side
(.leaf 340787924) (.leaf 1172))) (.size
(.leaf 93389957366095) (.leaf 93389957366095))) (.size
(.leaf 98131552239956) (.leaf 97788005187924)))) (.side
(.time 3 3
(.side
(.leaf 427295646) (.leaf 393741022)) (.leaf 116410986004830)) (.time 3 3
(.time 3 3
(.leaf 88785752424783) (.leaf 355467983)) (.leaf 97788003877199)))) (.size
(.side
(.side
(.leaf 477627102) (.leaf 444072670)) (.time 3 3
(.size
(.leaf 102529598751060) (.leaf 102529649082708)) (.leaf 407896596))) (.side
(.leaf 125207079027038) (.leaf 106584098210132)))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 79714779660618) (.leaf 84250265649482)) (.leaf 66520640127306)) (.side
(.time 3 3
(.leaf 304087944) (.leaf 320865160)) (.leaf 253756296))) (.size
(.side
(.side
(.leaf 24211440588604309839) (.leaf 321389258)) (.leaf 287834826)) (.leaf 92908919193928)))) (.side
(.time 3 3
(.side
(.time 3 3
(.size
(.leaf 424674014) (.leaf 1620)) (.leaf 1694)) (.leaf 97306966229322)) (.side
(.leaf 1822) (.leaf 1551))) (.time 3 3
(.leaf 1224) (.leaf 1352)))) (by decide +kernel)

private theorem LeafMid20p48 : Certified 3 20 29 0 13 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p46 LeafMid20p47

private theorem LeafMid20p49 : Certified 3 20 29 14 26 3 9 :=
  leafCert (.time 3 3
(.size
(.time 3 3
(.leaf 456) (.leaf 584)) (.leaf 584)) (.size
(.side
(.leaf 62122593616200) (.leaf 456)) (.leaf 904))) (by decide +kernel)

private theorem LeafMid20p50 : Certified 3 20 29 0 26 3 9 :=
  sideCert LeafMid20p48 LeafMid20p49

private theorem LeafMid20p51 : Certified 3 20 29 0 26 10 15 :=
  leafCert (.side
(.time 3 3
(.leaf 0) (.side
(.size
(.time 3 3
(.leaf 1672) (.leaf 1800)) (.leaf 0)) (.leaf 1344))) (.leaf 896)) (by decide +kernel)

private theorem LeafMid20p52 : Certified 3 20 29 0 26 3 15 :=
  sizeCert LeafMid20p50 LeafMid20p51

private theorem LeafMid20p53 : Certified 3 30 34 0 18 3 11 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.leaf 134003121717598) (.leaf 120809032515934)) (.side
(.leaf 511181726) (.leaf 460849886))) (.size
(.side
(.leaf 527958750) (.leaf 477627294)) (.side
(.leaf 527958942) (.leaf 1822)))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 27940434617805308244) (.leaf 111325691773268)) (.leaf 97581845446991)) (.side
(.leaf 110982144721236) (.leaf 372245199))) (.size
(.side
(.leaf 441451220) (.leaf 389808847)) (.leaf 438829775)))) (.side
(.time 3 3
(.side
(.leaf 1950) (.leaf 458228638)) (.side
(.leaf 2014) (.leaf 1822))) (.time 3 3
(.side
(.leaf 423363279) (.leaf 1418)) (.leaf 438305482)))) (.size
(.side
(.size
(.side
(.leaf 561512990) (.leaf 511181534)) (.side
(.leaf 561513182) (.leaf 1950))) (.size
(.side
(.leaf 124519881638228) (.leaf 110982143410511)) (.side
(.leaf 475005652) (.leaf 423363279)))) (.side
(.side
(.leaf 2142) (.leaf 1950)) (.side
(.leaf 475005652) (.leaf 422576847))))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 88510822351176) (.leaf 354419400)) (.leaf 270533320)) (.leaf 354419400)) (.size
(.side
(.leaf 26661398304855687496) (.leaf 304612234)) (.leaf 387973832)))) (.side
(.time 3 3
(.side
(.size
(.time 3 3
(.leaf 1940) (.leaf 2004)) (.leaf 2004)) (.leaf 1672)) (.side
(.size
(.leaf 2142) (.leaf 2142)) (.leaf 1800))) (.leaf 387973832))) (by decide +kernel)

private theorem LeafMid20p54 : Certified 3 35 39 0 18 3 11 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.leaf 40892748250901643614) (.leaf 544735966)) (.side
(.leaf 595067614) (.leaf 544736158))) (.size
(.side
(.leaf 611844830) (.leaf 561513374)) (.leaf 611844830))) (.time 3 3
(.size
(.side
(.leaf 34947996055575200084) (.leaf 31399159549207249236)) (.side
(.leaf 508560084) (.leaf 456917716))) (.size
(.side
(.leaf 137714172166676) (.leaf 475005652)) (.side
(.leaf 525337300) (.leaf 475005844))))) (.side
(.time 3 3
(.side
(.leaf 595067614) (.leaf 2078)) (.leaf 611844830)) (.time 3 3
(.side
(.leaf 508560084) (.leaf 456917711)) (.leaf 137370422477135)))) (.size
(.side
(.size
(.side
(.leaf 645399262) (.leaf 595067614)) (.leaf 44351539153001251166)) (.size
(.side
(.leaf 146510114193748) (.leaf 508560084)) (.side
(.leaf 558891732) (.leaf 508560276)))) (.side
(.leaf 645399262) (.side
(.leaf 558891732) (.leaf 507249556))))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 28967214925790314824) (.leaf 30120162818726560072)) (.leaf 354419400)) (.leaf 438305480)) (.size
(.leaf 32425979439610855752) (.leaf 471859912)))) (.side
(.time 3 3
(.side
(.size
(.leaf 611844830) (.leaf 2334)) (.size
(.leaf 522715852) (.leaf 1994))) (.side
(.leaf 2462) (.leaf 145960357069135))) (.leaf 471859912))) (by decide +kernel)

private theorem LeafMid20p55 : Certified 3 30 39 0 18 3 11 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p53 LeafMid20p54

private theorem LeafMid20p56 : Certified 3 30 39 19 36 3 11 :=
  leafCert (.time 3 3
(.size
(.leaf 236978696) (.leaf 904)) (.size
(.leaf 84112876503560) (.leaf 1224))) (by decide +kernel)

private theorem LeafMid20p57 : Certified 3 30 39 0 36 3 11 :=
  sideCert LeafMid20p55 LeafMid20p56

private theorem LeafMid20p58 : Certified 3 30 39 0 36 12 20 :=
  leafCert (.side
(.time 3 3
(.side
(.size
(.time 3 3
(.leaf 0) (.leaf 2120)) (.leaf 0)) (.leaf 1472)) (.size
(.side
(.time 3 3
(.leaf 2312) (.leaf 2440)) (.leaf 1800)) (.leaf 0))) (.leaf 1216)) (by decide +kernel)

private theorem LeafMid20p59 : Certified 3 30 39 0 36 3 20 :=
  sizeCert LeafMid20p57 LeafMid20p58

private theorem LeafMid20p60 : Certified 3 20 39 0 36 3 20 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p52 LeafMid20p59

theorem clear3_20_39 : Clear 3 20 39 :=
  checked 3 (by decide +kernel) LeafMid20p60

private theorem LeafMid20p62 : Certified 4 20 24 0 13 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.side
(.leaf 343409374) (.leaf 307233502)) (.side
(.leaf 360186590) (.leaf 1246))) (.time 3 3
(.time 3 3
(.size
(.side
(.leaf 980) (.leaf 842)) (.leaf 254280394)) (.size
(.leaf 271057354) (.leaf 1034))) (.size
(.leaf 287834570) (.leaf 287834826)))) (.side
(.time 3 3
(.side
(.leaf 1310) (.leaf 1172)) (.side
(.leaf 1374) (.leaf 1246))) (.time 3 3
(.leaf 1034) (.leaf 1098)))) (.size
(.side
(.side
(.leaf 103216846471646) (.time 3 3
(.leaf 343409374) (.leaf 360186590))) (.time 3 3
(.leaf 304612044) (.size
(.side
(.leaf 324010708) (.leaf 290456276)) (.leaf 322699727)))) (.side
(.side
(.leaf 393741022) (.leaf 357565150)) (.time 3 3
(.leaf 1162) (.leaf 321389260))))) (.time 3 3
(.size
(.side
(.leaf 236978632) (.leaf 648)) (.leaf 904)) (.size
(.leaf 70918686638536) (.leaf 1032)))) (.side
(.time 3 3
(.leaf 0) (.side
(.size
(.side
(.leaf 1502) (.leaf 1364)) (.leaf 0)) (.leaf 1224))) (.leaf 1024))) (by decide +kernel)

private theorem LeafMid20p63 : Certified 4 25 29 0 13 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.side
(.leaf 427295454) (.leaf 393741022)) (.leaf 116410986004958)) (.time 3 3
(.time 3 3
(.size
(.side
(.leaf 340787924) (.leaf 1172)) (.side
(.leaf 335545556) (.leaf 1172))) (.size
(.side
(.leaf 357565140) (.leaf 1236)) (.leaf 356254159))) (.leaf 96757347254740))) (.side
(.time 3 3
(.side
(.leaf 1630) (.leaf 385877214)) (.leaf 444072670)) (.time 3 3
(.time 3 3
(.leaf 339477199) (.leaf 356254415)) (.leaf 369099983)))) (.size
(.side
(.side
(.leaf 477627102) (.leaf 444072670)) (.time 3 3
(.size
(.side
(.leaf 393741022) (.leaf 357565140)) (.side
(.leaf 391119582) (.leaf 1364))) (.leaf 106927829811668))) (.side
(.leaf 477627102) (.time 3 3
(.size
(.leaf 391119572) (.leaf 1492)) (.leaf 407896788))))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 304611786) (.leaf 321389258)) (.leaf 254280394)) (.side
(.leaf 320864968) (.leaf 968))) (.size
(.side
(.side
(.time 3 3
(.leaf 339477199) (.leaf 356254415)) (.leaf 321389258)) (.leaf 1098)) (.side
(.side
(.leaf 355467983) (.leaf 1226)) (.leaf 1098))))) (.side
(.time 3 3
(.side
(.time 3 3
(.size
(.leaf 424674014) (.leaf 0)) (.leaf 1694)) (.leaf 1418)) (.side
(.leaf 1822) (.leaf 1551))) (.time 3 3
(.leaf 1224) (.leaf 1352)))) (by decide +kernel)

private theorem LeafMid20p64 : Certified 4 20 29 0 13 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p62 LeafMid20p63

private theorem LeafMid20p65 : Certified 4 20 29 14 26 3 9 :=
  leafCert (.time 3 3
(.size
(.time 3 3
(.leaf 456) (.leaf 584)) (.leaf 576)) (.size
(.side
(.leaf 236978632) (.leaf 456)) (.leaf 896))) (by decide +kernel)

private theorem LeafMid20p66 : Certified 4 20 29 0 26 3 9 :=
  sideCert LeafMid20p64 LeafMid20p65

private theorem LeafMid20p67 : Certified 4 20 29 0 26 10 15 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafMid20p68 : Certified 4 20 29 0 26 3 15 :=
  sizeCert LeafMid20p66 LeafMid20p67

private theorem LeafMid20p69 : Certified 4 30 34 0 18 3 11 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.leaf 511181534) (.leaf 460849886)) (.side
(.leaf 503318238) (.leaf 1758))) (.size
(.side
(.leaf 527958750) (.leaf 477627614)) (.leaf 138401218560478))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 407896788) (.leaf 424674004)) (.leaf 373031631)) (.side
(.leaf 424674004) (.leaf 1423))) (.size
(.side
(.leaf 441451220) (.leaf 389808847)) (.leaf 440140495)))) (.side
(.time 3 3
(.side
(.leaf 1950) (.leaf 1758)) (.leaf 527958750)) (.time 3 3
(.side
(.leaf 424674004) (.leaf 1418)) (.leaf 439354063)))) (.size
(.side
(.size
(.side
(.leaf 561513182) (.leaf 511182046)) (.side
(.leaf 561513694) (.leaf 1950))) (.size
(.side
(.leaf 475005652) (.leaf 423363284)) (.side
(.leaf 475005652) (.leaf 1615)))) (.side
(.leaf 561513182) (.side
(.leaf 1812) (.leaf 1615))))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 88511006900680) (.leaf 92908986302920)) (.leaf 1034)) (.leaf 354419400)) (.size
(.side
(.size
(.leaf 101705012216264) (.leaf 387973832)) (.leaf 1162)) (.leaf 387974344)))) (.side
(.time 3 3
(.side
(.size
(.time 3 3
(.leaf 1950) (.leaf 2014)) (.leaf 0)) (.leaf 438305480)) (.side
(.leaf 561513182) (.leaf 1802))) (.leaf 1480))) (by decide +kernel)

private theorem LeafMid20p70 : Certified 4 35 39 0 18 3 11 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.leaf 595067614) (.leaf 544735966)) (.leaf 155993538822878)) (.leaf 158330269467358)) (.time 3 3
(.size
(.side
(.leaf 508560084) (.leaf 458228436)) (.side
(.leaf 508560084) (.leaf 458228436))) (.size
(.side
(.leaf 527958750) (.leaf 475006164)) (.leaf 525337300)))) (.side
(.leaf 611844830) (.time 3 3
(.leaf 507249359) (.leaf 525337300)))) (.size
(.side
(.leaf 169187812573918) (.size
(.side
(.leaf 561513182) (.leaf 508560084)) (.leaf 558891732))) (.side
(.leaf 645399262) (.leaf 558891732)))) (.time 3 3
(.size
(.side
(.time 3 3
(.size
(.leaf 110501105238472) (.leaf 421528264)) (.leaf 438305480)) (.leaf 354419400)) (.leaf 438305480)) (.size
(.side
(.leaf 32426001567333220810) (.leaf 387973832)) (.leaf 471859912)))) (.side
(.time 3 3
(.side
(.leaf 611844830) (.size
(.leaf 524026575) (.leaf 1999))) (.side
(.leaf 2462) (.leaf 557581007))) (.leaf 1800))) (by decide +kernel)

private theorem LeafMid20p71 : Certified 4 30 39 0 18 3 11 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p69 LeafMid20p70

private theorem LeafMid20p72 : Certified 4 30 39 19 36 3 11 :=
  leafCert (.time 3 3
(.size
(.leaf 236978888) (.leaf 896)) (.leaf 84112826171848)) (by decide +kernel)

private theorem LeafMid20p73 : Certified 4 30 39 0 36 3 11 :=
  sideCert LeafMid20p71 LeafMid20p72

private theorem LeafMid20p74 : Certified 4 30 39 0 36 12 20 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafMid20p75 : Certified 4 30 39 0 36 3 20 :=
  sizeCert LeafMid20p73 LeafMid20p74

private theorem LeafMid20p76 : Certified 4 20 39 0 36 3 20 :=
  timeCert 3 3 (by decide +kernel) LeafMid20p68 LeafMid20p75

theorem clear4_20_39 : Clear 4 20 39 :=
  checked 3 (by decide +kernel) LeafMid20p76
end Erdos272.Cross.Solver
