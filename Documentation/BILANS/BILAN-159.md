# Bilan 159 — IX.G : dualité arithmétique polaire et invariants intrinsèques

## Périmètre et état formel
IX.G, puis IX.H, approuvées explicitement après 153. T15 (correspondance structurelle) et T16 (classification effective) restent objectifs directeurs. Accord d'élargissement connexe de IX.G lors de la validation de 156. Aucun changement de technique, d'outils ou de conventions fondamentales.

| Jalon | Modules | Noms historiques |
| --- | ---: | ---: |
| 153 (référence 152d) | 253 | 2722 |
| 154 | 254 | 2729 |
| 155b | 258 | 2743 |
| 156 | 262 | 2758 |
| 157 | 265 | 2774 |
| 158a | 268 | 2792 |

Gain de 15 modules (12 Reseaux, 3 Pavages) et 70 noms historiques, sans assimilation à un nombre de théorèmes indépendants. Cette orientation réemploie massivement les résultats VIII et IX.E.

158a : build global 3125 jobs, 268 modules, 2792 noms historiques audités, axiomes usuels uniquement, zéro avertissement, anomalie ou divergence ; 4487 constantes distinctes, 4512 occurrences, 569 imports, 25 redondances, 16 origines multiples, 1 origine externe et 1 différence de corps signalée (nombres inchangés depuis 154). Rapport promu temp/controle134-3hw88hto, sources d952be5d859ba5f0c7f79ac497649c1bb1c58e9b695fbc95b13bb4c7b5d86a93.
Les tests témoins réussissent. Origine externe rapportée en 154 : Submodule.quotEquivOfEq.congr_simp, propriétaire Mathlib.RingTheory.TensorProduct.Quotient, type et corps concordants ; la différence de corps déjà signalée au bilan VIII est comptabilisée séparément. Le maintien des nombres n'assure pas à lui seul l'identité de toutes les variantes. Le présent lot vérifie le rapport promu et les empreintes, sans recompiler Lean.

## Résultat central
Soient deux réseaux unitaires G_H, G_V avec pôles distingués. Leurs complétions polaires sont supposées incidence-duales, éventuellement après une identification bijective des arêtes préservant l'arête polaire et une réorientation individuelle des arêtes. Les hypothèses de IsIncidenceDual, notamment connexité et rangs complémentaires, ne sont pas remplacées par une simple égalité de comptages. Alors les quotients polaires Q_H=K_H/Zp_H et Q_V=K_V/Zp_V des réseaux originaux sont Z-linéairement équivalents. Pour des complétions directement incidence-duales, le transport naturel de chaque classe d'arête envoie la classe polaire complétée sur celle de l'autre réseau, au signe déterminé par les orientations des arêtes polaires. Dans la convention opposée de VIII, le signe est négatif.

La preuve utilise le conoyau de Gram présenté comme quotient du module entier des arêtes par la somme des cycles et des coupures. Naturalité sur les vecteurs de base, échange des deux réseaux entiers, transport du sous-module engendré et équivalences de complétion de 151a fournissent la composition. Références Lean : CriticalEdgeClasses, CriticalMarkedDuality, CommonPolarQuotient, SignedPolarDuality. Le théorème concerne la structure du quotient, pas seulement son cardinal. Il ne prétend pas identifier les groupes critiques originaux.

## Acquis complémentaires
- IX.G.1 (154) : classe d'un vecteur d'arête dans la présentation du groupe critique, différence des deux sources ancrées ; spécialisation à l'arête polaire.
- IX.G.2–4 (155b) : propriétés de transport exact, à signe près ou du sous-module engendré ; équivalence des quotients, dualité marquée des complétions, quotient commun des réseaux originaux.
- IX.G.5 (156) : calcul des quotients via projection d'une coordonnée Smith sur ZMod d, d diviseur du facteur correspondant, annulation de la marque, surjectivité et égalité des cardinaux.
- IX.G.6 (157) : transport exact par égalité du laplacien entier à sol commun ; réorientation et réindexation d'arêtes, identification signée des complétions. Changement de sol b→r, sous connexité : p(a,b) devient p(a,r)−p(b,r). Échange des pôles : signe opposé et équivalence des quotients.
- IX.G.7 (158a) : réindexation des sommets et des pôles, préservant exactement la marque. Conoyau d'une matrice carrée modulo la classe d'un vecteur de base : équivalence avec le conoyau de la matrice privée de cette ligne. Appliqué au laplacien entier ancré en b et a≠b, le quotient polaire est présenté par les lignes hors de a,b et les colonnes hors de b. Ce n'est pas le laplacien principal réduit aux deux pôles. Aucun rang maximal n'est nécessaire pour cette équivalence algébrique ; la finitude s'obtient sous les hypothèses antérieures.

## Exemples certifiés
Les structures affichées sont les équivalences de modules entiers avec ZMod, et non de simples égalités de cardinal.

| Pavage | K horizontal original | K vertical original | Q commun | m |
| --- | --- | --- | --- | ---: |
| 32×33 | ZMod 2 × ZMod 32 | ZMod 66 | ZMod 2 | 2 |
| 112×112 | ZMod 37632 | ZMod 2 × ZMod 18816 | ZMod 336 | 336 |
| 130×79 | ZMod 130 | ZMod 79 | ZMod 1 | 1 |

Les facteurs 1 sont omis dans K. Le quotient trivial signifie que la classe polaire engendre K ; m>1 n'implique pas que K soit non cyclique. Le carré illustre l'égalité du cardinal des groupes originaux sans égalité de structure. Les trois exemples possèdent un quotient cyclique ; aucune cyclicité générale n'en est déduite. Les signes des classes polaires dans les complétions sont également certifiés. Voir ETUDE-156 et les trois modules PolarQuotient de Pavages.

## Limites et suite
Invariance sous les opérations démontrées et sous dualité polaire compatible, non indépendance de toutes les présentations possibles d'un même pavage. Aucune classification générale des quotients, aucune cyclicité ni scindage généraux, aucune forme normale de Smith rectangulaire générale certifiée. Les équivalences sont celles des modules entiers, sans assertion d'isométrie pour un accouplement de monodromie. Les théorèmes T15/T16 restent à établir. Ce bilan n'est ni une revue exhaustive de la bibliothèque ni une revendication d'originalité.

Clôture documentaire IX.G en 159 sous réserve de confirmation de l'installation. Rapport 158a conservé. IX.H, déjà approuvée, constitue la prochaine orientation : rang graphique et indépendance, suppression-contraction, définition du polynôme de Tutte, récurrence, dualité, spécialisations électriques et exemples. La formule polaire T(G⁺−e;1,1)/T(G⁺/e;1,1) reste un objectif à formaliser sous les hypothèses adéquates, notamment connexité du réseau original et pôles distincts. Tenir compte des boucles, arêtes parallèles et sommets isolés ; la contraction doit conserver les indices des autres arêtes.
