# Bilan 153 — IX.E : théorie arithmétique des invariants électriques

## Périmètre et état formel
Orientation explicitement choisie par l'utilisateur, poursuivie selon les règles 116 et 125 en économisant le quota. VII et VIII restent clôturées. Aucun changement de technique, d'outils ou de conventions fondamentales. Gain depuis 145 : 40 modules (20 Pavages et 20 Reseaux) et 201 noms historiques, pas un décompte de théorèmes indépendants.

| Jalon | Modules | Noms historiques |
| --- | ---: | ---: |
| 145 (référence 144a) | 213 | 2521 |
| 147b (146 et 147) | 219 | 2585 |
| 148b | 225 | 2609 |
| 149 | 230 | 2638 |
| 150a | 240 | 2671 |
| 151a | 248 | 2702 |
| 152d | 253 | 2722 |

152d : build global 3110 jobs, 253 modules, 2722 noms historiques audités, axiomes usuels uniquement, zéro avertissement, anomalie ou divergence ; 4320 constantes distinctes, 4343 occurrences, 532 imports, 25 redondances, 15 origines multiples et une différence de corps signalée (nombre inchangé). Rapport promu temp/controle134-un6d4_dq, sources d0b9ce06227b955011b8c0b3422e5fe6831f6b0f1197f00cf79221afc5e83da1.
Les tests témoins réussissent. La différence de corps reste comptabilisée séparément des divergences d'audit, comme au bilan VIII ; le nombre inchangé ne constitue pas par lui-même une preuve d'identité des variantes. Le présent lot vérifie le rapport promu et les empreintes, sans recompiler Lean. La validation scientifique est ciblée sur cette orientation, non une revue indépendante exhaustive.

## Acquis généraux
Notations : pavage primitif de dimensions naturelles positives w,h ; présentation électrique horizontale compatible, unitaires, connexes au sol, courant des pièces égal à leurs côtés, divergence au pôle haut w. τ est le nombre d'arbres, F le nombre de forêts enracinées aux deux pôles, K le conoyau entier du laplacien réduit, p la classe de la source polaire. Les énoncés Lean explicitent les hypothèses, notamment les deux pôles distincts et les données de potentiel. La transposition échange les dimensions, à appliquer à la présentation verticale avec ses hypothèses propres.

- IX.E.1 (146, consolidé en 147b) : k = PGCD(τ,F), facteur du rapport réduit ; il module le nombre d'arbres de la complétion τ+F. Dans une présentation primitive, τ=mw, F=mh, k=m PGCD(w,h), m>0. Ne pas confondre primitivité des pièces et coprimalité des dimensions.
- IX.E.2 (147b) : dénominateurs exacts des potentiels de tension et de courant unitaires : respectivement h et w. Tout multiplicateur naturel effaçant les dénominateurs est multiple du dénominateur exact. Traduction en solvabilité entière avec source polaire multipliée.
- IX.E.3 (148b) : groupe critique ancré K, ordre de p caractérisé par les multiples de la source dans l'image du laplacien, cardinal |K|=τ. Dans le cas primitif, ordre de p = w.
- IX.E.4 (149) : m=[K:<p>] ; le quotient polaire a cardinal m, et p engendre K exactement lorsque m=1. m>1 ne prouve pas que K soit non cyclique. Les résultats s'appliquent aux présentations compatibles au-delà des seuls réseaux de niveaux.
- IX.E.5 (150a) : certificat entier LAR=diag(d), avec inverses entiers et équivalence Z-linéaire du conoyau avec le produit de ZMod d_i. Les six certificats numériques sont entièrement vérifiés ; pas de théorème général d'existence ou d'unicité de Smith.
- IX.E.6 (151a) : quotient par la classe polaire invariant par complétion (mise à jour de rang un), ordre polaire complété w+h, coordonnées de Smith vérifiées dans les six groupes originaux. Ni scindage général du quotient ni identification des groupes critiques avant et après ajout d'arête.
- IX.E.7 (152d) : pour réseau connexe, K ≃ Z^E/(ker B + im Bᵀ), B incidence entière. Surjectivité entière de l'incidence ancrée par les flots de chemins. Échange intégral des réseaux de cycles et de coupures sous dualité d'incidence. Indépendance de l'ancrage et équivalence Z-linéaire des groupes critiques des complétions duales, certifiée dans les trois exemples. Nul besoin de supposer un plongement plan, mais la dualité d'incidence est une hypothèse substantielle.

## Exemples : six réseaux originaux et leurs complétions
| Pavage | τ horizontal / vertical | F horizontal / vertical | k | m | τ de chaque complétion | Ordre polaire complété |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 32×33 | 64 / 66 | 66 / 64 | 2 | 2 | 130 | 65 |
| 112×112 | 37632 / 37632 | 37632 / 37632 | 37632 | 336 | 75264 | 224 |
| 130×79 | 130 / 79 | 79 / 130 | 1 | 1 | 209 | 209 |

| Pavage | Facteurs Smith h | Coordonnées polaires h | Facteurs Smith v | Coordonnées polaires v |
| --- | --- | --- | --- | --- |
| 32×33 | 2,32 | 0,5 | 66 | 34 |
| 112×112 | 37632 | 33936 | 2,18816 | 1,4872 |
| 130×79 | 130 | 23 | 79 | 38 |

Facteurs 1 omis ; coordonnées dépendantes des certificats particuliers (ETUDE-150 et 151). Les deux groupes critiques originaux du carré ont même cardinal, mais leurs décompositions montrent qu'ils diffèrent (le premier est cyclique et le second ne l'est pas : conséquence mathématique de la structure, non un prédicat de cyclicité formalisé séparément). La dualité des complétions ne doit pas être confondue avec une dualité des groupes originaux. Dans les deux orientations du 130×79, la classe polaire engendre le groupe ; les complétions sont également engendrées par leur classe polaire, par invariance de l'index. Les valeurs d'ordre complété sont les spécialisations arithmétiques de la formule générale, pas de nouveaux certificats de Smith.

## Limites et clôture
La signification de k et de m est établie, sans loi générale sur leur distribution en fonction des dimensions ou du nombre de pièces. Les groupes critiques des complétions sont identifiés entre eux, mais leurs facteurs de Smith n'ont pas été calculés ici ; la correspondance des classes polaires sous l'équivalence duale n'est pas établie. Restent notamment : classification des quotients polaires, dépendance de m à la présentation, invariants d'une famille paramétrée, critères de cyclicité et de scindage, forme normale de Smith générale. Aucune affirmation d'originalité bibliographique ni de résolution de ces questions ouvertes. Les références et les preuves détaillées sont dans ETUDE-146–152.

Clôture documentaire de IX.E en 153, sous réserve de confirmation de l'installation ; le rapport 152d est conservé. Aucune nouvelle orientation ni transition méthodologique sans accord de l'utilisateur.
