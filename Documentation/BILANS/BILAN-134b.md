# Bilan intermédiaire 134b · deuxième transition

## Référence confirmée le 15 décembre 2026

Retour WSL du lot 134b. Les deux contrôles consolidés se trouvent dans temp/controle134-p8k4o7s0 et temp/controle134-xzgsc0cn. Le dossier temp/import134b-965hvy8d contient la sauvegarde et les mesures. Empreinte du groupe Lean après recentrage : b90b0878c878e11a427fc57a1ab3d7914717a3666d50e6305a376c8dd451a541. Configuration 132, 174 modules, 8882 tâches Lake. Les deux builds globaux incrémentaux ont pris 17 s chacun. Aucun avertissement projet. Les huit builds ciblés totalisent 298,06 s.

## Inventaire et validation

2945 occurrences, 2930 noms distincts, huit noms dans plusieurs tables, aucune résolution externe ni différence de corps signalée entre occurrences et résolution. Par exemple Square.area.eq_1 apparaît dans Pavages.Area et Pavages.Bounds. Les 2298 constantes de type noyau theorem incluent les auxiliaires. Les autres catégories comprennent 350 définitions ordinaires, 215 abréviations, 18 inductifs structures comprises, 31 constructeurs et 18 récurseurs. Les catégories de présentation restent heuristiques.

| Groupe | Direct historique | Référence transitive retrouvée | Hors fermeture retrouvée |
|---|---:|---:|---:|
| Ensemble | 1788 | 787 | 355 |
| Privés | 0 | 10 | 13 |
| Candidats publics localisés | 1788 | 120 | 62 |
| theorem | 1442 | 669 | 187 |

Les lignes se recoupent. Cette fermeture de références locales ne reconstitue pas l’exécution interne de Lean. Le contrôle par constante retrouve les 1788 noms, sans divergence d’axiomes, et examine directement 1142 noms supplémentaires. Aucun écart à la politique propext, Classical.choice, Quot.sound. Tests sur témoins temporaires, y compris privé, axiome isolé, dépendance transitive, sorryAx, choix classique, variantes simulées et six sorties dégradées. Deux corrections après 134 : option et typage en 134a, origines multiples et affichage des univers en 134b. Aucun gain de généralité mathématique revendiqué.

L’ancien et le nouveau contrôle utilisent Lean. Leur accord ne garantit ni la correction du noyau ni l’adéquation scientifique. Conserver Verifier.sh, #print axioms et le contrôle consolidé à la demande. Retirer les directives affecterait 173 sources. Revoir séparément l’opportunité et le coût. Aucun changement de preuve, définition ou énoncé dans 134b. Le seul changement Lean concerne les imports de Pavages.WideRectangleArithmetic. Les comparaisons n’ont signalé aucun ajout, retrait ou changement sur les champs contrôlés. Il ne s’agit pas d’une comparaison terme à terme des preuves avant et après.

## Imports et performances

Six imports ciblés remplacent un import global. Les relations directes passent de 298 à 303, les modules atteignant Mathlib global de 170 à 168, les redondances structurelles restent à 13. Seuls WideRectangleArithmetic et WideRectangleSizes perdent leur dernier chemin global.

| Ordre des essais isolés | Global | Ciblé |
|---|---:|---:|
| Global puis ciblé, 134 | 43,29 s / 6142112 Kio | 4,27 s / 1812656 Kio |
| Ciblé puis global, 134b | 29,49 s / 5673180 Kio | 4,40 s / 1793908 Kio |

Le gain local persiste en ordre inverse. RSS maximale par commande, sans addition des processus. Les six autres cibles prennent chacune entre 46 et 51 s. Les contrôles historiques complets passent de 54,72 à 44,80 s et les inspections de 50,99 à 42,77 s, sans attribution causale. Le nombre de modules chargés par l’inspecteur reste 11187. Boucle finale 4357 ms dont 21 ms cumulées mesurées pour les axiomes, résolution en millisecondes. Inventaire final 6576271 octets.

## Suite

Étapes 4 et 5 opérationnelles dans le périmètre décrit. Revue des 62 candidats et de la classification en cours. Étape 7 partielle, graphe et relations formelles à confronter à la lecture mathématique. Étape 10 partielle, gain local confirmé sans gain global démontré. Les deux prochains imports globaux touchent 46 et 67 modules avec 23 en commun. Évaluer les variantes sur copies avant toute reconstruction étendue. Aucune nouvelle orientation scientifique engagée.
