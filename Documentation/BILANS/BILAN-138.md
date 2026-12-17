# Deuxième transition méthodologique · bilan 138

La transition porte sur les outils et les imports. VII était clôturée en 132. Les règles 116 et 125, les énoncés, les preuves sources, les conventions, Lean 4.33.1 et le manifeste verrouillé ont été conservés. Aucun nouvel axe scientifique engagé.

## Résultats démontrés

- **Étape 4.** Inventaire régénérable de 2 945 occurrences pour 2 930 noms distincts, sur 174 modules. Huit noms apparaissent dans plusieurs tables. L’origine retenue par Lean et les occurrences sont conservées. Les 2 298 constantes de catégorie theorem incluent les auxiliaires. Les autres catégories sont 350 définitions ordinaires, 215 abréviations, 18 inductifs dont les structures, 31 constructeurs et 18 récurseurs. L’index public est une aide à la recherche. Les indices de génération et les positions dans le source ne donnent pas un décompte certain des résultats mathématiques.
- **Étape 5.** Vérification des noms, effectifs, types rendus, dépendances et axiomes. Les témoins contrôlent une déclaration saine, un axiome isolé, une dépendance privée transitive, une preuve incomplète, le choix classique et des rapports invalides. Aucun nom de l’audit historique perdu. En 137, aucun axiome interdit, aucune divergence, aucun avertissement projet. Seuls propext, Classical.choice et Quot.sound sont acceptés. Les deux contrôles partagent Lean. Ils ne constituent pas une vérification par un noyau indépendant.
- **Étape 7, partielle.** Graphe des imports, dépendants inverses, références de types et de corps. Aucun retour de Reseaux ou Topologie vers Pavages. Les 11 imports directs conservés malgré un chemin alternatif correspondent chacun à une utilisation relevée dans les expressions. Les deux retraits testés puis validés en 137 concernent SplitApplications vers ThomsonPrinciple et EdgeReorientation vers PolarCrossIncidence. Les dépendances mathématiques restent à interpréter par domaine.
- **Étape 10, partielle.** De cinq imports globaux de Mathlib à zéro, de 170 modules avec chemin global à zéro. Les arêtes directes passent de 298 à 335 en 137. Le nombre d’arêtes seul ne mesure pas la charge. L’inspecteur importe également Lean et son compteur inclut les bibliothèques externes.

| Mesure locale WSL, cache persistant | 134b avant le premier recentrage | 137 après installation |
|---|---:|---:|
| Tâches du build Lake | 8 882 | 3 375 |
| Build global incrémental | 17 s | 2 s |
| Verifier.sh --audit, build inclus | 54,72 s | 5,17 s |
| Inspection et répétition des commandes historiques | 50,99 s | 10,58 s |
| Maximum RSS de cette commande | 5 320 296 Kio | 4 040 556 Kio |
| Modules chargés par l’inspecteur | 11 187 | 5 679 |

Ces observations portent sur des processus séparés et des caches non purgés. Les temps peuvent varier. L’effet sur une reconstruction complète à froid reste à mesurer. La commande d’inspection inclut le chargement, l’écriture des résultats et les commandes historiques. Sa boucle mesurée en 137 prend 3 795 ms, dont environ 15 ms cumulées pour les axiomes à résolution milliseconde. Les mesures RSS ne sont pas la somme des processus simultanés.

## Couverture et décision sur l’audit

En 137, 1 788 noms sont contrôlés directement par la sélection historique, 787 autres sont atteints par la fermeture locale des références et 355 restent hors de cette fermeture. Les 2 930 sont contrôlés par le nouveau mécanisme. Les 62 candidats publics localisés hors fermeture correspondent à des auxiliaires probables liés aux inductifs et constructeurs. Les dix cas restant après le tri 136 sont deux auxiliaires d’élimination et huit noms en congr_simp. Aucun résultat manuscrit manifestement omis n’a été identifié. Il s’agit d’une appréciation de la classification. La fermeture locale n’est pas une trace exacte du calcul transitif de Lean.

Conserver Verifier.sh comme entrée ordinaire et le contrôle consolidé à la demande aux jalons. Garder les 1 783 directives et les cinq noms complémentaires. Leur suppression générale toucherait 173 fichiers, supprimerait la référence comparative et imposerait une reconstruction étendue. Le gain net et le coût de migration restent inconnus. Le contrôle automatisé ne remplace ni la relecture des hypothèses et des cas limites ni la validation conceptuelle.

## Expériences, limites et reprise

Le [bilan 134b](BILAN-134b.md) décrit les deux corrections de l’inspecteur. 135a a remplacé le parcours récursif fragile par un parcours itératif. 136 a compilé les 174 copies en 186 essais. La comparaison 136a puis celle de l’installation 137 confirment des chemins d’instances d’ordre différents. Dans les deux environnements, 2 922 types sont structurellement identiques et 23 convertibles. Sur les 565 corps traités, 557 sont identiques et 8 convertibles. Pas de comparaison terme à terme des corps de théorèmes. L’empreinte structurelle seule ne permet pas de trancher la convertibilité.

137 a changé les imports de 25 fichiers. Premier passage sur 168 cibles, 156 succès, une erreur de tactique, 11 suspensions. La reprise de 46 cibles a réussi avec quatre imports RingTheory. Total ciblé 682 s dont environ 170 s de reprise. Pic RSS des cibles 3 606 784 Kio. Les imports de secours fournissaient indirectement linear_combination. Le lot 138 vise à rendre cette dépendance explicite dans PolarCrossIncidence. Aucun gain de généralité revendiqué, aucun coût isolé des avertissements disponible. Les changements de style n’ont pas été étendus.

**138 validé localement.** 174 modules, 332 relations directes, zéro import global de Mathlib. Les quatre imports RingTheory ont été remplacés par un import explicite de la tactique dans le module utilisateur. Les 46 cibles ont compilé. Aucun avertissement projet, aucune divergence d’axiomes. Le contrôle des conversions dans les deux sens porte sur les états 137 et 138. Inspection en 10.65 s, RSS 3760664 Kio, 5320 modules chargés. Verifier.sh --audit en 5.45 s, build inclus.

Groupe Lean SHA-256 `90c441bbb794c880e2d9283527e8f2da5441a528f3e8d1ca7d9661c7bbd7f584`. Rapport `temp/controle134-kbhas1pw/rapport.json`. Sauvegarde `temp/installation138-exj_ifaq`.

Voir [mode d’emploi](../../Outils/LISTING.md), [état de référence](../ETAT-REFERENCE.md) et [évolutions](../../EVOLUTIONS.md). Conserver le dernier dossier de contrôle, le pointeur et les journaux de comparaison utiles. Les sauvegardes techniques ne sont pas nettoyées automatiquement. Réévaluer l’utilité des grands outils externes selon les besoins. Une étude d’exemples explicites reste une proposition scientifique future.
