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

## Notice technique historique conservée le 22 décembre 2026

Les indications suivantes proviennent de l’ancien inventaire des outils. Elles conservent leur portée historique ; les procédures anciennes ne constituent pas une autorisation de réexécution.


- theorie.py pilote les contrôles, les rapports et la consultation.
- Inspection.lean.in est le modèle Lean complété avec les imports et modules attendus.
- Les fichiers générés sont dans temp/controle134-… hors des trois bibliothèques. Conserver le dossier du dernier contrôle et temp/dernier-controle.json ensemble.

### Utilisation depuis ~/Theorie

```bash
python3 Outils/theorie.py controle
python3 Outils/theorie.py etat
python3 Outils/theorie.py chercher widePair
python3 Outils/theorie.py imports WideRectangleArithmetic
python3 Outils/theorie.py diff temp/controle134-AAA temp/controle134-BBB
```

La commande ordinaire bash Verifier.sh reste inchangée. Le contrôle consolidé est volontairement séparé. Il impose la configuration 132, vérifie HEAD et statut Git des paquets, sonde un module témoin éphémère, exécute Verifier.sh --audit puis inspecte les modules élaborés. Le témoin doit produire un avertissement pour la preuve incomplète. Les journaux détaillés sont locaux. Si la sonde échoue, le contrôle global est suspendu. Lire la première erreur du journal indiqué et transmettre le résumé. En cas d’échec, aucun nouveau pointeur de succès n’est publié.

### Lecture et limites

- depart.json et rapport.json décrivent les états et les empreintes. etat compare les entrées, les documents de travail et les pièces enregistrées. Un changement de documents seul ne touche pas les preuves. Aucun contrôle cryptographique des caches binaires partagés, des fichiers Git ignorés ou du noyau. Comparaisons au début et à la fin, sans verrouillage concurrent.
- inventaire.jsonl couvre les constantes des tables ModuleData des modules attendus, avec contrôle d’origine. Les imports externes ne sont pas inventoriés. Noms internes privés conservés. Les métadonnées de position et le nom donnent des indices de génération, sans séparation parfaite. Une déclaration générée peut avoir une position. L’index public index.tsv ajoute tous les noms historiques. Le résultat de chercher provient du dernier succès. Les signatures sont des rendus Lean, le hash de type un indice structurel susceptible de collision ou de variation de présentation. Confirmer tout changement significatif par relecture et #check.
- couverture.json répartit chaque catégorie selon l’ancien audit. La fermeture parcourt les références locales au type et au corps disponible. Elle ne reconstitue pas le parcours interne exact de collectAxioms. Le nouveau contrôle appelle cette fonction pour chaque entrée. ecarts.json compare les axiomes à une répétition des commandes historiques car Verifier.sh efface son journal détaillé. Les deux contrôles partagent Lean. Une erreur commune reste possible. L’absence de preuve incomplète est évaluée via les dépendances à sorryAx. Aucun résultat conceptuel ou mathématique nouveau.
- imports.json décrit les chemins entre modules du projet, en s’arrêtant aux imports externes explicites. Une arête redondante ne vaut pas recommandation de suppression. Les références aux constantes ne capturent pas toutes les tactiques et notations.
- mesures.jsonl conserve les temps muraux et le maximum RSS Linux par commande avec wait4, sans somme des processus simultanés. elapsedMs et axiomsMs mesurent la boucle et le cumul des appels en millisecondes, hors chargement initial. Les essais isolés ne sont plus relancés par la commande ordinaire. Le script de livraison 134a mesure dans l’ordre inverse, ciblé puis initial. Une compilation isolée ne valide ni le gain ni les dépendants.
- La commande diff signale les changements et les rapprochements possibles. Aucun renommage n’est déduit automatiquement. Le contrôle exige un corpus non vide, des modules non vides et les conventions d’import actuelles. Toute évolution des cinq fichiers techniques demande une revue du verrou.

### Expérience 134b
Le script de livraison, distinct de la commande controle, compare les deux variantes sur copie après validation de la référence. Il ne modifie que les imports de Pavages/WideRectangleArithmetic.lean, avec sauvegarde dans temp/import134b-…/original.txt. Les descendants sont traités dans l’ordre des dépendances. Une divergence des noms, types rendus, empreintes de types, natures, modules, visibilités ou ensembles d’axiomes empêche la promotion. Un retour arrière rétablit le texte puis demande à Lake de remettre le cache en cohérence. En cas d’interruption brutale, comparer le fichier avec original.txt et candidat.txt avant toute restauration. Le rapport du dernier succès conserve l’état contrôlé, même si les sources ont changé depuis.

### Provenance et comparaison 134b

Le compteur end dénombre les occurrences dans les tables de modules. distinct dénombre les noms différents, multiple les noms présents dans plusieurs tables, external les noms dont la résolution est extérieure au corpus ou absente (absence bloquante). Voir origines.json et les champs owner, occurrences et variants de l’inventaire. Le champ module désigne la table du module retenu si elle est locale, sinon la première occurrence locale. Un nom rencontré dans une table locale n’est pas nécessairement une déclaration mathématique du projet. Les informations de documentation et de position sont résolues par nom.

Chaque paire module et nom doit être unique. Les effectifs bruts sont vérifiés avant regroupement. Le contrôle par nom porte sur la constante résolue dans l’environnement commun. Pour une occurrence de corps différent, les axiomes des références du type et du corps sont aussi recueillis dans cet environnement. Un type différent, une nature différente, une origine absente, un axiome propre ou une dépendance interdite bloquent la promotion. Ce contrôle ne rejoue pas chaque module dans son environnement isolé. La fermeture historique s’arrête aux variantes non résolues localement avec le même corps. La comparaison des anciens noms utilise les options d’affichage rétablies après l’inventaire. Les tests incluent un témoin Classical.choice et une simulation Python de double occurrence.

### Utilisation après 138

Les numéros 134 et 134b dans les messages et chemins désignent la version des outils. Le dernier rapport est indiqué par temp/dernier-controle.json. La commande etat contrôle les empreintes et le statut des paquets. Un écart limité aux documents est attendu juste après la rédaction du bilan. La sauvegarde du lot contient documents.json avec les empreintes postérieures au contrôle. Vérifier tout écart de sources ou de configuration avant de citer un résultat actuel.

Pour trouver une signature, employer par exemple `python3 Outils/theorie.py chercher Tiling.IsPerfect`. La recherche porte sur une sous-chaîne du nom, de l’espace ou du module. Pour les dépendances, `python3 Outils/theorie.py imports Graphes.IncidenceSpaces`. Les fichiers enregistrés dans le dossier du contrôle permettent aussi une analyse ciblée hors ligne. Les conversions 137 et 138 sont des vérifications supplémentaires propres à ces installations. La commande diff indique une variation de typeHash sans trancher sa portée mathématique. Conserver les scripts de livraison et les dossiers de comparaison utiles. Voir le [bilan](BILAN-138.md).

### Architecture 161
- Architecture161.json : correspondance historique et exceptions de dépendances aux exemples déjà existantes.
- Migration161.py : contrôle comparatif conditionnant la promotion.
- Inspection.lean.in : empreintes de types et corps, brutes et normalisées pour les noms privés ; ordre historique des imports conservé par theorie.py.
- Après échec post-installation, reprendre via python3 Outils/Migration161.py ; ne pas promouvoir avec le contrôle ordinaire avant résolution.

161 validée : comparaison complète dans temp/controle134-y8vg115v/migration161.json ; référence renforcée temp/migration161-rxgplalv. Le contrôle ordinaire reprend après promotion, sans relancer la migration. Les rapports historiques restent intacts. Les empreintes normalisées sont des empreintes structurelles, pas une preuve cryptographique de l’identité des expressions.

### 183a — Verrou de publication actualisé
Sur approbation explicite, seule la constante d'empreinte du verrou
dans theorie.py est actualisée, à la suite de la divergence de
.gitignore exactement démontrée par l'empreinte d'archive. Aucune
modification des vérifications, tests, inspections ou critères de
promotion. Empreintes complètes et justification : [Bilan 183](BILAN-183.md).
