import Solution.LeafCertified
namespace Erdos272.Cross.Solver
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem LeafMid900p0 : Certified 0 900 929 0 119 54 83 :=
  leafCert (.side
(.leaf 3112183811250858482484362807414627241716309042849028805708111555484574898002008024927306694358667433098762018268117743345493281995011715525209503604468613406) (.leaf 4728394449286260179177835433701491588202974)) (by decide +kernel)

private theorem LeafMid900p1 : Certified 0 930 959 0 119 57 83 :=
  leafCert (.side
(.leaf 46751553512951657146194925604874532178543123538661708945249542101431117427705309491646894972250442260278763633638637692327084925878334719666946398) (.leaf 71184037045398180962790157058526)) (by decide +kernel)

private theorem LeafMid900p2 : Certified 0 900 959 0 119 27 83 :=
  timeCert 54 57 (by decide +kernel) LeafMid900p0 LeafMid900p1

private theorem LeafMid900p3 : Certified 0 900 929 120 179 54 83 :=
  leafCert (.leaf 1428441079162477659480506100862370216732057323441328207445064204522779836830) (by decide +kernel)

private theorem LeafMid900p4 : Certified 0 900 929 180 239 54 83 :=
  leafCert (.time 67 69
(.leaf 18854208811783150446525778060136197373798518951844227772192915860) (.leaf 279977004623568975337058757943810449421380660757528980)) (by decide +kernel)

private theorem LeafMid900p5 : Certified 0 900 929 120 239 54 83 :=
  sideCert LeafMid900p3 LeafMid900p4

private theorem LeafMid900p6 : Certified 0 930 959 120 239 57 83 :=
  leafCert (.side
(.leaf 1196702847288806942646178395351477827275673043422) (.time 70 72
(.leaf 285589170910919642542960907701440976216859441722556820) (.leaf 4237537131757608529297802140969830708150676))) (by decide +kernel)

private theorem LeafMid900p7 : Certified 0 900 959 120 239 27 83 :=
  timeCert 54 57 (by decide +kernel) LeafMid900p5 LeafMid900p6

private theorem LeafMid900p8 : Certified 0 900 959 0 239 27 83 :=
  sideCert LeafMid900p2 LeafMid900p7

private theorem LeafMid900p9 : Certified 0 900 959 0 119 84 140 :=
  leafCert (.time 54 57
(.size
(.side
(.leaf 59422) (.leaf 55582)) (.leaf 59422)) (.size
(.side
(.leaf 61342) (.leaf 57502)) (.leaf 61342))) (by decide +kernel)

private theorem LeafMid900p10 : Certified 0 900 959 120 239 84 140 :=
  leafCert (.time 54 57
(.size
(.side
(.leaf 51742) (.leaf 226163599016378456177901972)) (.side
(.leaf 51742) (.leaf 47892))) (.size
(.side
(.leaf 53662) (.leaf 61664277189371938186767272771988)) (.side
(.leaf 53662) (.leaf 49812)))) (by decide +kernel)

private theorem LeafMid900p11 : Certified 0 900 959 0 239 84 140 :=
  sideCert LeafMid900p9 LeafMid900p10

private theorem LeafMid900p12 : Certified 0 900 959 0 239 27 140 :=
  sizeCert LeafMid900p8 LeafMid900p11

private theorem LeafMid900p13 : Certified 0 900 929 240 299 54 83 :=
  leafCert (.time 67 69
(.leaf 17311548289294519782005494451488681275377204077812751048383660436) (.leaf 982392663302084701253393872621406705356723192212)) (by decide +kernel)

private theorem LeafMid900p14 : Certified 0 900 929 300 359 54 83 :=
  leafCert (.leaf 683324360998481261944261515486589700915901469444000705799807411251775624776511075666000742343543697268640902197900017543730496038748337629702168464655480739053715474974559730307353480790348) (by decide +kernel)

private theorem LeafMid900p15 : Certified 0 900 929 240 359 54 83 :=
  sideCert LeafMid900p13 LeafMid900p14

private theorem LeafMid900p16 : Certified 0 930 959 240 299 57 83 :=
  leafCert (.leaf 204828753967007738288635853298652080992571285780143934452568637151255970598212119385430147947753840647946565736101992289251627867578321204086371937550065793324173912070335057381060605279411896660) (by decide +kernel)

private theorem LeafMid900p17 : Certified 0 930 959 300 359 57 83 :=
  leafCert (.leaf 716008468718963126414555462224924162346278166328076292355299044922303058041705965176563952761198712128547257984746947534566364140407957934146313288271910626017034087720579103296778938351951) (by decide +kernel)

private theorem LeafMid900p18 : Certified 0 930 959 240 359 57 83 :=
  sideCert LeafMid900p16 LeafMid900p17

private theorem LeafMid900p19 : Certified 0 900 959 240 359 27 83 :=
  timeCert 54 57 (by decide +kernel) LeafMid900p15 LeafMid900p18

private theorem LeafMid900p20 : Certified 0 900 959 360 478 27 83 :=
  leafCert (.time 54 57
(.leaf 810899964541906886646332893664265559136008667594) (.leaf 58667014557753961104398133076547981133491518860527812477386)) (by decide +kernel)

private theorem LeafMid900p21 : Certified 0 900 959 240 478 27 83 :=
  sideCert LeafMid900p19 LeafMid900p20

private theorem LeafMid900p22 : Certified 0 900 959 240 478 84 140 :=
  leafCert (.side
(.time 54 57
(.size
(.side
(.leaf 208029711722159018557309332) (.leaf 40204)) (.leaf 44042)) (.size
(.side
(.leaf 217096658828042047314723284) (.leaf 42124)) (.leaf 45964))) (.leaf 38282)) (by decide +kernel)

private theorem LeafMid900p23 : Certified 0 900 959 240 478 27 140 :=
  sizeCert LeafMid900p21 LeafMid900p22

private theorem LeafMid900p24 : Certified 0 900 959 0 478 27 140 :=
  sideCert LeafMid900p12 LeafMid900p23

private theorem LeafMid900p25 : Certified 0 900 959 0 478 141 253 :=
  leafCert (.side
(.size
(.side
(.leaf 61342) (.time 54 57
(.leaf 51732) (.leaf 53652))) (.side
(.leaf 61342) (.leaf 53652))) (.leaf 45962)) (by decide +kernel)

private theorem LeafMid900p26 : Certified 0 900 959 0 478 27 253 :=
  sizeCert LeafMid900p24 LeafMid900p25

private theorem LeafMid900p27 : Certified 0 900 959 479 956 27 140 :=
  leafCert (.leaf 798756362366622039470501428165147947789145971275552368050019432905714957586323410688144514528491042665116763395365248857330621498841285701905560241043288951825274112256277180511901655321582860311578585234971748380224023241659810039482460668234) (by decide +kernel)

private theorem LeafMid900p28 : Certified 0 900 959 479 956 141 253 :=
  leafCert (.leaf 30664) (by decide +kernel)

private theorem LeafMid900p29 : Certified 0 900 959 479 956 27 253 :=
  sizeCert LeafMid900p27 LeafMid900p28

private theorem LeafMid900p30 : Certified 0 900 959 0 956 27 253 :=
  sideCert LeafMid900p26 LeafMid900p29

private theorem LeafMid900p31 : Certified 0 900 959 0 956 254 480 :=
  leafCert (.side
(.size
(.side
(.size
(.side
(.leaf 61342) (.leaf 53652)) (.leaf 61327)) (.leaf 45962)) (.leaf 61320)) (.leaf 30656)) (by decide +kernel)

private theorem LeafMid900p32 : Certified 0 900 959 0 956 27 480 :=
  sizeCert LeafMid900p30 LeafMid900p31

theorem clear0_900_959 : Clear 0 900 959 :=
  checked 27 (by decide +kernel) LeafMid900p32

private theorem LeafMid900p34 : Certified 2 900 929 0 119 54 83 :=
  leafCert (.side
(.leaf 112731748537004280698028989171527835101439647152983284964104260722660295057174498378334) (.leaf 105446740191157796682081007020939639201530621506537761759409964186139403987654966510174)) (by decide +kernel)

private theorem LeafMid900p35 : Certified 2 930 959 0 119 57 83 :=
  leafCert (.side
(.leaf 443932550669088046041612933131403401384366295906565786614770986250457762298856030) (.leaf 1587457341952581761015035493151170327169536023435284970577984749060715184734)) (by decide +kernel)

private theorem LeafMid900p36 : Certified 2 900 959 0 119 27 83 :=
  timeCert 54 57 (by decide +kernel) LeafMid900p34 LeafMid900p35

private theorem LeafMid900p37 : Certified 2 900 929 120 179 54 83 :=
  leafCert (.time 67 69
(.leaf 1132253703703442328616125388978441390805211939412) (.leaf 16787997090980054486891105057766376020)) (by decide +kernel)

private theorem LeafMid900p38 : Certified 2 900 929 180 239 54 83 :=
  leafCert (.time 67 69
(.leaf 1046507359767808984326851118604881753662800527956) (.leaf 15540223252163403722409870158650671700)) (by decide +kernel)

private theorem LeafMid900p39 : Certified 2 900 929 120 239 54 83 :=
  sideCert LeafMid900p37 LeafMid900p38

private theorem LeafMid900p40 : Certified 2 930 959 120 179 57 83 :=
  leafCert (.time 70 72
(.leaf 4482540726710100584078082432704826173817438) (.leaf 17411072714004838270016402622613291614)) (by decide +kernel)

private theorem LeafMid900p41 : Certified 2 930 959 180 239 57 83 :=
  leafCert (.time 70 72
(.leaf 4155869654465999659153242809570328688198228) (.leaf 16164921467956479638988938831274705492)) (by decide +kernel)

private theorem LeafMid900p42 : Certified 2 930 959 120 239 57 83 :=
  sideCert LeafMid900p40 LeafMid900p41

private theorem LeafMid900p43 : Certified 2 900 959 120 239 27 83 :=
  timeCert 54 57 (by decide +kernel) LeafMid900p39 LeafMid900p42

private theorem LeafMid900p44 : Certified 2 900 959 0 239 27 83 :=
  sideCert LeafMid900p36 LeafMid900p43

private theorem LeafMid900p45 : Certified 2 900 959 0 119 84 140 :=
  leafCert (.time 54 57
(.size
(.leaf 112731742052626081135704661059534914681721444770087962602692843493833080134863448179038) (.leaf 59422)) (.size
(.leaf 443932518865773480009760483302417803312972860692255875415954558418630697897427422) (.leaf 61342))) (by decide +kernel)

private theorem LeafMid900p46 : Certified 2 900 959 120 239 84 140 :=
  leafCert (.time 54 57
(.size
(.side
(.leaf 16787997090980054486891105057766376020) (.leaf 15540223245973679914060482099782877775)) (.leaf 51727)) (.size
(.side
(.leaf 17411072714004233802314764617272787540) (.leaf 4237111818715056370366178107689498179535444)) (.leaf 14063240015))) (by decide +kernel)

private theorem LeafMid900p47 : Certified 2 900 959 0 239 84 140 :=
  sideCert LeafMid900p45 LeafMid900p46

private theorem LeafMid900p48 : Certified 2 900 959 0 239 27 140 :=
  sizeCert LeafMid900p44 LeafMid900p47

private theorem LeafMid900p49 : Certified 2 900 929 240 359 54 83 :=
  leafCert (.leaf 1505170950409474195333470148845702549674184271049125852186823552732058147940091225078755548482551415114) (by decide +kernel)

private theorem LeafMid900p50 : Certified 2 930 959 240 359 57 83 :=
  leafCert (.leaf 1570788472152964553064645215655697496505222585316755630278110833892701770122321264859217731390657790282) (by decide +kernel)

private theorem LeafMid900p51 : Certified 2 900 959 240 359 27 83 :=
  timeCert 54 57 (by decide +kernel) LeafMid900p49 LeafMid900p50

private theorem LeafMid900p52 : Certified 2 900 959 360 478 27 83 :=
  leafCert (.time 54 57
(.leaf 45013986333850893121443464741450) (.leaf 47390831209278823249249783251530)) (by decide +kernel)

private theorem LeafMid900p53 : Certified 2 900 959 240 478 27 83 :=
  sideCert LeafMid900p51 LeafMid900p52

private theorem LeafMid900p54 : Certified 2 900 959 240 478 84 140 :=
  leafCert (.side
(.time 54 57
(.leaf 207982505171025811135267402) (.leaf 56898209502064724145845849031242)) (.leaf 180781665006324617849602634)) (by decide +kernel)

private theorem LeafMid900p55 : Certified 2 900 959 240 478 27 140 :=
  sizeCert LeafMid900p53 LeafMid900p54

private theorem LeafMid900p56 : Certified 2 900 959 0 478 27 140 :=
  sideCert LeafMid900p48 LeafMid900p55

private theorem LeafMid900p57 : Certified 2 900 959 0 478 141 253 :=
  leafCert (.side
(.size
(.side
(.leaf 61342) (.leaf 53644)) (.leaf 61322)) (.leaf 45962)) (by decide +kernel)

private theorem LeafMid900p58 : Certified 2 900 959 0 478 27 253 :=
  sizeCert LeafMid900p56 LeafMid900p57

private theorem LeafMid900p59 : Certified 2 900 959 479 717 27 140 :=
  leafCert (.size
(.leaf 274736274683824649674136560189156450747394534169519799930469186584572164404715645118922237576726167480173130) (.leaf 30664)) (by decide +kernel)

private theorem LeafMid900p60 : Certified 2 900 959 718 956 27 140 :=
  leafCert (.leaf 7642875046957750422762652360823143870019087710749250532565111315181603270813351743953306184) (by decide +kernel)

private theorem LeafMid900p61 : Certified 2 900 959 479 956 27 140 :=
  sideCert LeafMid900p59 LeafMid900p60

private theorem LeafMid900p62 : Certified 2 900 959 479 956 141 253 :=
  leafCert (.leaf 30664) (by decide +kernel)

private theorem LeafMid900p63 : Certified 2 900 959 479 956 27 253 :=
  sizeCert LeafMid900p61 LeafMid900p62

private theorem LeafMid900p64 : Certified 2 900 959 0 956 27 253 :=
  sideCert LeafMid900p58 LeafMid900p63

private theorem LeafMid900p65 : Certified 2 900 959 0 956 254 480 :=
  leafCert (.leaf 61320) (by decide +kernel)

private theorem LeafMid900p66 : Certified 2 900 959 0 956 27 480 :=
  sizeCert LeafMid900p64 LeafMid900p65

theorem clear2_900_959 : Clear 2 900 959 :=
  checked 27 (by decide +kernel) LeafMid900p66

private theorem LeafMid900p68 : Certified 3 900 929 0 119 54 83 :=
  leafCert (.side
(.leaf 91063985748539149800366675754129636611247103756565170619294) (.leaf 18037395436425785530990030994651218846)) (by decide +kernel)

private theorem LeafMid900p69 : Certified 3 930 959 0 119 57 83 :=
  leafCert (.side
(.leaf 358605840034300716891610486686645229354184036016718750) (.leaf 271545592978482475793122590)) (by decide +kernel)

private theorem LeafMid900p70 : Certified 3 900 959 0 119 27 83 :=
  timeCert 54 57 (by decide +kernel) LeafMid900p68 LeafMid900p69

private theorem LeafMid900p71 : Certified 3 900 929 120 239 54 83 :=
  leafCert (.side
(.leaf 79294419994689123368174570585615262081055187298195105907614) (.leaf 1322154447229130225555619831022191162533426960061752019158296315905501561556)) (by decide +kernel)

private theorem LeafMid900p72 : Certified 3 930 959 120 239 57 83 :=
  leafCert (.side
(.leaf 4565059951626037502461298459752539088225182) (.leaf 5245818554582526224366748179505977808562027859148419740411852472976084)) (by decide +kernel)

private theorem LeafMid900p73 : Certified 3 900 959 120 239 27 83 :=
  timeCert 54 57 (by decide +kernel) LeafMid900p71 LeafMid900p72

private theorem LeafMid900p74 : Certified 3 900 959 0 239 27 83 :=
  sideCert LeafMid900p70 LeafMid900p73

private theorem LeafMid900p75 : Certified 3 900 959 0 239 84 140 :=
  leafCert (.side
(.time 54 57
(.size
(.side
(.leaf 59422) (.leaf 55582)) (.leaf 59422)) (.size
(.side
(.leaf 61342) (.leaf 57502)) (.leaf 61342))) (.time 54 57
(.size
(.side
(.leaf 51742) (.leaf 12554601748)) (.leaf 3554996361626516)) (.size
(.side
(.leaf 53662) (.leaf 3423055066957076)) (.leaf 966508637748856882068)))) (by decide +kernel)

private theorem LeafMid900p76 : Certified 3 900 959 0 239 27 140 :=
  sizeCert LeafMid900p74 LeafMid900p75

private theorem LeafMid900p77 : Certified 3 900 929 240 359 54 83 :=
  leafCert (.side
(.leaf 1216005587888927887481869521698462250142563982684440357619883027695721513679) (.leaf 3420009780446683740843274972529283173974922)) (by decide +kernel)

private theorem LeafMid900p78 : Certified 3 930 959 240 359 57 83 :=
  leafCert (.side
(.leaf 1269011100932233685236516539788508410301868277339842642381630002835194118868) (.leaf 3583515084555622756748671217513267052151692)) (by decide +kernel)

private theorem LeafMid900p79 : Certified 3 900 959 240 359 27 83 :=
  timeCert 54 57 (by decide +kernel) LeafMid900p77 LeafMid900p78

private theorem LeafMid900p80 : Certified 3 900 959 360 478 27 83 :=
  leafCert (.leaf 72626284749482755265807408819268754046482146546772736034719512729473557923856942367434) (by decide +kernel)

private theorem LeafMid900p81 : Certified 3 900 959 240 478 27 83 :=
  sideCert LeafMid900p79 LeafMid900p80

private theorem LeafMid900p82 : Certified 3 900 959 240 478 84 140 :=
  leafCert (.side
(.time 54 57
(.leaf 14292451064763251626439605501576086410) (.leaf 268694258859686963974782332422844047725731321129468810)) (.leaf 38282)) (by decide +kernel)

private theorem LeafMid900p83 : Certified 3 900 959 240 478 27 140 :=
  sizeCert LeafMid900p81 LeafMid900p82

private theorem LeafMid900p84 : Certified 3 900 959 0 478 27 140 :=
  sideCert LeafMid900p76 LeafMid900p83

private theorem LeafMid900p85 : Certified 3 900 959 0 478 141 253 :=
  leafCert (.side
(.size
(.side
(.leaf 61342) (.leaf 14064550804)) (.side
(.leaf 61342) (.leaf 53647))) (.leaf 45962)) (by decide +kernel)

private theorem LeafMid900p86 : Certified 3 900 959 0 478 27 253 :=
  sizeCert LeafMid900p84 LeafMid900p85

private theorem LeafMid900p87 : Certified 3 900 959 479 956 27 253 :=
  leafCert (.size
(.leaf 221915807805729121452705507616379828454749268492483115839309860413607199270503304) (.leaf 30664)) (by decide +kernel)

private theorem LeafMid900p88 : Certified 3 900 959 0 956 27 253 :=
  sideCert LeafMid900p86 LeafMid900p87

private theorem LeafMid900p89 : Certified 3 900 959 0 956 254 480 :=
  leafCert (.side
(.size
(.leaf 61322) (.leaf 0)) (.leaf 30664)) (by decide +kernel)

private theorem LeafMid900p90 : Certified 3 900 959 0 956 27 480 :=
  sizeCert LeafMid900p88 LeafMid900p89

theorem clear3_900_959 : Clear 3 900 959 :=
  checked 27 (by decide +kernel) LeafMid900p90

private theorem LeafMid900p92 : Certified 4 900 959 0 119 27 83 :=
  leafCert (.time 54 57
(.side
(.leaf 1325155335635672063805701186497442129049713902814) (.leaf 3819566618117854)) (.side
(.leaf 19906623731608875518395503252591871198) (.leaf 3951508214777566))) (by decide +kernel)

private theorem LeafMid900p93 : Certified 4 900 959 120 239 27 83 :=
  leafCert (.time 54 57
(.side
(.leaf 64053519948575668576398844888286) (.leaf 279977098822178031618976221204650759786459892450067668)) (.side
(.leaf 966688967139370993374) (.leaf 291201431396879366030780520719911813377417454380123348))) (by decide +kernel)

private theorem LeafMid900p94 : Certified 4 900 959 0 239 27 83 :=
  sideCert LeafMid900p92 LeafMid900p93

private theorem LeafMid900p95 : Certified 4 900 959 0 239 84 140 :=
  leafCert (.side
(.time 54 57
(.size
(.side
(.leaf 59422) (.leaf 55582)) (.leaf 59422)) (.size
(.side
(.leaf 61342) (.leaf 57502)) (.leaf 61342))) (.time 54 57
(.size
(.side
(.leaf 51742) (.leaf 47892)) (.leaf 13561234644)) (.size
(.side
(.leaf 53662) (.leaf 49812)) (.leaf 3686937824068820)))) (by decide +kernel)

private theorem LeafMid900p96 : Certified 4 900 959 0 239 27 140 :=
  sizeCert LeafMid900p94 LeafMid900p95

private theorem LeafMid900p97 : Certified 4 900 959 240 359 27 83 :=
  leafCert (.time 54 57
(.side
(.leaf 257528433672775362795367622174128652604544768589956308) (.leaf 49770172526001308471065775703244)) (.side
(.leaf 14918773549499409111039619098599228628) (.leaf 52147012565725960140355395388620))) (by decide +kernel)

private theorem LeafMid900p98 : Certified 4 900 959 360 478 27 83 :=
  leafCert (.leaf 4031569036046268471914275514364508366034337631502117749938897851778250) (by decide +kernel)

private theorem LeafMid900p99 : Certified 4 900 959 240 478 27 83 :=
  sideCert LeafMid900p97 LeafMid900p98

private theorem LeafMid900p100 : Certified 4 900 959 240 478 84 140 :=
  leafCert (.side
(.time 54 57
(.leaf 207982528229543864370201802) (.leaf 14915528351583377227073011420657878218)) (.leaf 38282)) (by decide +kernel)

private theorem LeafMid900p101 : Certified 4 900 959 240 478 27 140 :=
  sizeCert LeafMid900p99 LeafMid900p100

private theorem LeafMid900p102 : Certified 4 900 959 0 478 27 140 :=
  sideCert LeafMid900p96 LeafMid900p101

private theorem LeafMid900p103 : Certified 4 900 959 0 478 141 253 :=
  leafCert (.side
(.size
(.side
(.leaf 61342) (.leaf 53652)) (.side
(.leaf 61342) (.leaf 53652))) (.leaf 45962)) (by decide +kernel)

private theorem LeafMid900p104 : Certified 4 900 959 0 478 27 253 :=
  sizeCert LeafMid900p102 LeafMid900p103

private theorem LeafMid900p105 : Certified 4 900 959 479 956 27 253 :=
  leafCert (.size
(.leaf 683831047797303012151490264930851975175126123722) (.leaf 30664)) (by decide +kernel)

private theorem LeafMid900p106 : Certified 4 900 959 0 956 27 253 :=
  sideCert LeafMid900p104 LeafMid900p105

private theorem LeafMid900p107 : Certified 4 900 959 0 956 254 480 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafMid900p108 : Certified 4 900 959 0 956 27 480 :=
  sizeCert LeafMid900p106 LeafMid900p107

theorem clear4_900_959 : Clear 4 900 959 :=
  checked 27 (by decide +kernel) LeafMid900p108
end Erdos272.Cross.Solver
