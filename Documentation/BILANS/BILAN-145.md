# Bilan 145 — VIII : exemples et interfaces

## Périmètre et validation
Orientation approuvée en 139, après 138 (174 modules, 1788 noms historiques). Les cinq lots sont formellement validés, décisions et versions inchangées. État de référence 144a : 213 modules (134 Pavages, 77 Reseaux, 2 Topologie), 2521 noms historiques, 3972 constantes distinctes (3992 occurrences), 436 imports directs, 25 redondances structurelles. Gain de 39 modules et 733 noms historiques, non un décompte de théorèmes indépendants.

| Jalons validés | Modules | Noms historiques |
| --- | ---: | ---: |
| 138 | 174 | 1788 |
| 140c | 176 | 1843 |
| 141d | 183 | 1988 |
| 142b | 194 | 2154 |
| 143a | 202 | 2321 |
| 144a | 213 | 2521 |

Build global 3060 jobs, tests témoins OK, axiomes usuels uniquement, zéro avertissement, anomalie ou divergence d'audit. Rapport promu temp/controle134-34v7fns7. Sources SHA-256 58744e7d21329c19d92bd84e5380be32e0cce5748d82cd3a5fe51854de697094. 13 origines multiples, une variante de corps : widePair.eq_def dans WideExample2 et WideExample4, propriétaire retenu WideExample2, deux types concordants. Il s'agit du lemme d'équation généré pour la récurrence widePair, utilisée par les deux modules. Les contrôles d'axiomes (y compris les références de la variante) ne signalent rien d'interdit. La cause exacte de la différence structurelle des corps n'a pas été isolée ; ni égalité des corps ni défaut du noyau n'en sont déduits. La promotion est conforme au protocole 134b ; conserver les origines et le rapport. Pas de nouveau build pour un changement purement documentaire. 145 vérifie les empreintes et le rapport existant.

## Acquis et relecture critique
- VIII.1 : réseaux unitaires à deux pôles et deux faisceaux en série, boucles, parallèles, réorientations, potentiels, conductances, résistances, énergies, arbres et forêts. Les cas vides sont distingués ; ne pas étendre sans hypothèses les formules nécessitant accès à la frontière. ETUDE-140.
- VIII.2 : deux interfaces réutilisables, IntegerCertificates et LevelPresentation. Le 32×33 est parfait, primitif et simple, ordre neuf ; les présentations couvrent les niveaux (pas les composantes fermées). Conductances 32/33 et 33/32, dénombrements (64,66) et (66,64), reconstruction indexée. Ni classification de l'ordre neuf ni normalisation générale. ETUDE-141 et les résultats antérieurs.
- VIII.3 : critère exact par coins d'un sous-pavage rectangulaire propre de plusieurs pièces, certificat naturel et tests témoins (bandes de 1, 2, 3 pièces). Ce n'est pas un test de perfection. Carré 112×112, ordre 21, parfait, primitif, simple ; réseaux à 11 et 13 niveaux, quatre mineurs 37632, 75264 arbres pour chaque complétion, reconstruction et simplicité certifiées. Ne pas en déduire minimalité ou unicité. ETUDE-142.
- VIII.4 : certificats de cycles et de rotations, cartes marquées Euler 2 pour les deux exemples, reconstruction sur les quotients associés. Les trois parallèles donnent des rotations de caractéristiques 2 et 0 : l'incidence seule ne fixe pas une carte. Unicité de rotation conditionnelle à l'injectivité des couples d'origines, pas d'unicité de plongement ni de canonisation générale. ETUDE-143.
- VIII.5 : pour la famille large existante, 3n+4 pièces, perfection exactement n≥2 ; pour n>0 PGCD des côtés 1 ou 3, primitivité exactement n%3≠1. Présentation horizontale pour n≥2 : n+4 niveaux, pas un nombre de composantes fermées. Les exemples n=2 et n=4 (130×79 et 2913×1101) sont simples et parfaits ; seul le premier est primitif. Pour 130×79 : deux réseaux de 6 et 7 sommets, 10 arêtes, conductances inverses 130/79 et 79/130, arbres/forêts (130,79) et (79,130), 209 arbres sur chaque complétion ; reconstruction indexée simple, parfaite, primitive. Pas de généralisation de la simplicité aux autres indices, ni calcul analogue complet pour n=4. ETUDE-144.

Validation conceptuelle : conventions antérieures et accord 139 ; aucune modification des structures fondamentales. Validation mathématique : études 140–144, calculs exacts, relecture ciblée des hypothèses et des interfaces, témoins ; pas de revue exhaustive indépendante de l'ensemble du corpus. Validation formelle : retours de compilation et contrôle consolidé de chaque lot ; les deux audits partagent Lean, et le nombre de noms historiques n'est pas une mesure de complétude mathématique. Ajustements d'élaboration, conversions, indices, doublons et linters corrigés sans affaiblissement annoncé des énoncés ; la règle 125 n'impose pas de masquer les avertissements. La règle 116 regroupe les correctifs et les branches indépendantes.

## Limites et proposition
VIII a atteint le périmètre approuvé. Restent notamment ouverts : classification à ordre neuf, minimalité et unicité du carré parfait simple d'ordre 21, spectres et simplicité à rapport fixé, simplicité générale de la famille large, normalisation et réalisation commune des cartes/dessins, poids et mineurs généraux. Aucun de ces points n'est déclaré acquis.

Proposition scientifique à discuter, non engagée : classification des rectangles parfaits simples à l'ordre minimal neuf, en distinguant équivalence par similitude/réindexation et symétries, et en étudiant d'abord la littérature et la possibilité d'un certificat fini exhaustif. Ne pas présumer un résultat d'unicité ni confondre énumération avec preuve d'exhaustivité. Variante : différer ce chantier coûteux et faire une pause. Aucun passage à IX, aucune transition méthodologique sans accord de l'utilisateur.
