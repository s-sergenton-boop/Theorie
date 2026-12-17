# Bilan 169 — IX.H : polynôme de Tutte et structure matroïdale des réseaux électriques

## Périmètre et état formel

Orientation approuvée après IX.G, réalisée après migration architecturale 161/162. Aucun changement de technique, d’outils ni de conventions. Les objectifs T15 et T16 restent directeurs, non accomplis dans leur généralité.

| Jalon | Modules | Déclarations historiques |
| --- | ---: | ---: |
| 161/162 | 268 | 2792 |
| 164a | 274 | 2837 |
| 165d | 279 | 2878 |
| 166a | 282 | 2907 |
| 168a | 288 | 2981 |

Gain : 20 modules (16 Graphes, 1 Reseaux, 3 Exemples) et 189 noms de déclarations dans la sélection historique. Il ne s’agit pas de 189 théorèmes indépendants. La configuration et les outils de 161 demeurent inchangés.

168a : 288 modules, 2981 noms historiques audités, axiomes usuels uniquement, 4750 constantes distinctes, 4775 occurrences, 608 imports et 25 redondances, build global 3150 jobs. Zéro avertissement, anomalie ou divergence. Tests témoins réussis. Rapport promu temp/controle134-07ohmir8/rapport.json.

L’inspection compte 266 abréviations, 3797 théorèmes, 614 définitions, 20 récurseurs, 33 constructeurs et 20 inductifs. Les 16 origines multiples, une externe et une différence de corps signalée ont les mêmes nombres qu’en 161 ; cette seule égalité des comptes ne garantit pas l’identité de chaque occurrence. Les observations déjà documentées restent à distinguer du zéro anomalie/divergence. Sources : b5b0d157e62c05d8e24a19826d84ac88400511175de39dd06d2674cd33c37ab8.
Clôture documentaire : contrôle en lecture seule du rapport promu et de ses pièces, sans reconstruction Lean.

## Acquis

- IX.H.1 : rang d’un ensemble d’indices défini par le rang de l’incidence restreinte sur ℚ ; égalité avec le rang sur tout corps et avec le nombre de sommets moins le nombre de composantes, y compris les sommets isolés. Axiomes du rang (borne par le cardinal, monotonie, sous-modularité). Indépendance équivalente à l’absence de circulation non nulle, augmentation, extension et maximalité des bases. Caractérisation des forêts par le critère de pont et des bases par conservation de la connexité. [163](../ETUDES/ETUDE-163.md), [164](../ETUDES/ETUDE-164.md).
- IX.H.2 : suppression d’un indice ; contraction en identifiant les extrémités, puis retrait de l’indice contracté. Les arêtes parallèles demeurent distinctes, aucune perte de sommet lors de la contraction d’une boucle. Transport du rang par double restriction. Formule r_C(A)+r_G({e})=r_G(A∪{e}), identité des bases complètes et arbres couvrants sous connexité. [165](../ETUDES/ETUDE-165.md).
- IX.H.3–4 : somme génératrice des rangs R_G(x,y)=Σ_{A⊆E} x^(r(E)−r(A)) y^(|A|−r(A)), puis T_G(X,Y)=R_G(X−1,Y−1), véritable polynôme dans MvPolynomial (Fin 2) ℤ. Partition des parties avec et sans l’indice e, formule uniforme et lois usuelles : boucle facteur Y, pont facteur X (contraction), arête ordinaire somme des deux mineurs. T(1,1) compte les bases, et sous connexité les arbres ; T(2,2)=2^|E|. [166](../ETUDES/ETUDE-166.md).
- IX.H.5 : pour deux réseaux incidence-duaux, sur indices communs, complémentation des bases et formule r_D(S)+r_G(E)=|S|+r_G(E\S). Échange du corang et de la nullité des parties complémentaires, d’où T_D(X,Y)=T_G(Y,X). [167](../ETUDES/ETUDE-167.md).
- IX.H.6 : la complétion d’un réseau connexe à pôles distincts a une arête polaire ordinaire. Le polynôme du mineur de suppression s’identifie par la formule de rang à celui du réseau original. La valeur (1,1) du mineur contracté est le nombre de forêts séparant les pôles, via suppression-contraction et le comptage des arbres de la complétion. Les valeurs sont positives et donnent les rapports électriques, avec échange sous dualité des complétions. [167](../ETUDES/ETUDE-167.md).
- IX.H.7 : six orientations des trois exemples certifiés ; valeurs numériques et identités polynomiales sous dualité, rapports électriques. [168](../ETUDES/ETUDE-168.md).

## Théorème électrique central

Pour un réseau unitaire connexe G à pôles distincts s,t, et sa complétion G⁺ d’arête polaire e_p :
T_{G⁺\e_p}(1,1)=τ(G), T_{G⁺/e_p}(1,1)=F_{s,t}(G), toutes deux positives. Ainsi Ceff(G)=T_{G⁺\e_p}(1,1)/T_{G⁺/e_p}(1,1) et Reff est le rapport inverse. Références Lean : Network.polarDelete_tutte_one_one, Network.polarContract_tutte_one_one, Network.effectiveConductance_eq_polarTutte_ratio, Network.effectiveResistance_eq_polarTutte_ratio, positivités et Network.polarDual_tutte_one_one_cross.

Cette formule relie les déterminants, comptages et invariants arithmétiques de IX.E aux rangs et aux mineurs. Elle ne postule pas qu’un polynôme de Tutte non marqué détermine la position des pôles.

## Exemples certifiés

| Pavage | H suppression | H contraction | V suppression | V contraction | T(1,1) complété H/V | T(2,2) original H/V | T(2,2) complété H/V |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32×33 | 64 | 66 | 66 | 64 | 130 | 512 | 1024 |
| 112×112 | 37632 | 37632 | 37632 | 37632 | 75264 | 2097152 | 4194304 |
| 130×79 | 130 | 79 | 79 | 130 | 209 | 1024 | 2048 |

Les conductances horizontales sont 32/33, 1, 130/79 ; les verticales sont inverses. Les complétions verticales conservent leurs orientations certifiées. Le théorème de dualité bivariée est instancié dans chaque exemple ; les valeurs (1,1) reposent sur les certificats antérieurs de déterminants et de connexité, non sur l’énumération de toutes les parties.

## Limites et suites possibles (non engagées)
- Les résultats graphiques établissent des axiomes de rang et de bases sur les indices, non une intégration complète à une interface Matroid de Mathlib, ni la théorie des matroïdes orientés ou réguliers.
- La dualité suppose IsIncidenceDual ; pas de théorème de Whitney ni d'indépendance vis-à-vis de toute présentation. Pas de classification, ni de détermination du graphe à partir du polynôme.
- Les exemples donnent des spécialisations exactes et des identités symboliques, pas les coefficients complets du polynôme. Le lien avec les activités, un algorithme certifié efficace d’évaluation, des invariances générales et la classification canonique restent envisageables.
- Rester dans la démarche T15/T16 : un approfondissement des matroïdes et de la 2-isomorphie, une théorie des accouplements du Jacobien, ou une énumération canonique certifiée constituent des pistes distinctes à soumettre. Aucun nouveau choix substantiel ne résulte de ce bilan.

Clôture 169 documentaire uniquement, à confirmer par l’installation. Rapport 168a maintenu.
