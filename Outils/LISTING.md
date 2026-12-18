# Outils de Theorie · lot 134b

- theorie.py pilote les contrôles, les rapports et la consultation.
- Inspection.lean.in est le modèle Lean complété avec les imports et modules attendus.
- Les fichiers générés sont dans temp/controle134-… hors des trois bibliothèques. Conserver le dossier du dernier contrôle et temp/dernier-controle.json ensemble.

## Utilisation depuis ~/Theorie

```bash
python3 Outils/theorie.py controle
python3 Outils/theorie.py etat
python3 Outils/theorie.py chercher widePair
python3 Outils/theorie.py imports WideRectangleArithmetic
python3 Outils/theorie.py diff temp/controle134-AAA temp/controle134-BBB
```

La commande ordinaire bash Verifier.sh reste inchangée. Le contrôle consolidé est volontairement séparé. Il impose la configuration 132, vérifie HEAD et statut Git des paquets, sonde un module témoin éphémère, exécute Verifier.sh --audit puis inspecte les modules élaborés. Le témoin doit produire un avertissement pour la preuve incomplète. Les journaux détaillés sont locaux. Si la sonde échoue, le contrôle global est suspendu. Lire la première erreur du journal indiqué et transmettre le résumé. En cas d’échec, aucun nouveau pointeur de succès n’est publié.

## Lecture et limites

- depart.json et rapport.json décrivent les états et les empreintes. etat compare les entrées, les documents de travail et les pièces enregistrées. Un changement de documents seul ne touche pas les preuves. Aucun contrôle cryptographique des caches binaires partagés, des fichiers Git ignorés ou du noyau. Comparaisons au début et à la fin, sans verrouillage concurrent.
- inventaire.jsonl couvre les constantes des tables ModuleData des modules attendus, avec contrôle d’origine. Les imports externes ne sont pas inventoriés. Noms internes privés conservés. Les métadonnées de position et le nom donnent des indices de génération, sans séparation parfaite. Une déclaration générée peut avoir une position. L’index public index.tsv ajoute tous les noms historiques. Le résultat de chercher provient du dernier succès. Les signatures sont des rendus Lean, le hash de type un indice structurel susceptible de collision ou de variation de présentation. Confirmer tout changement significatif par relecture et #check.
- couverture.json répartit chaque catégorie selon l’ancien audit. La fermeture parcourt les références locales au type et au corps disponible. Elle ne reconstitue pas le parcours interne exact de collectAxioms. Le nouveau contrôle appelle cette fonction pour chaque entrée. ecarts.json compare les axiomes à une répétition des commandes historiques car Verifier.sh efface son journal détaillé. Les deux contrôles partagent Lean. Une erreur commune reste possible. L’absence de preuve incomplète est évaluée via les dépendances à sorryAx. Aucun résultat conceptuel ou mathématique nouveau.
- imports.json décrit les chemins entre modules du projet, en s’arrêtant aux imports externes explicites. Une arête redondante ne vaut pas recommandation de suppression. Les références aux constantes ne capturent pas toutes les tactiques et notations.
- mesures.jsonl conserve les temps muraux et le maximum RSS Linux par commande avec wait4, sans somme des processus simultanés. elapsedMs et axiomsMs mesurent la boucle et le cumul des appels en millisecondes, hors chargement initial. Les essais isolés ne sont plus relancés par la commande ordinaire. Le script de livraison 134a mesure dans l’ordre inverse, ciblé puis initial. Une compilation isolée ne valide ni le gain ni les dépendants.
- La commande diff signale les changements et les rapprochements possibles. Aucun renommage n’est déduit automatiquement. Le contrôle exige un corpus non vide, des modules non vides et les conventions d’import actuelles. Toute évolution des cinq fichiers techniques demande une revue du verrou.

## Expérience 134b
Le script de livraison, distinct de la commande controle, compare les deux variantes sur copie après validation de la référence. Il ne modifie que les imports de Pavages/WideRectangleArithmetic.lean, avec sauvegarde dans temp/import134b-…/original.txt. Les descendants sont traités dans l’ordre des dépendances. Une divergence des noms, types rendus, empreintes de types, natures, modules, visibilités ou ensembles d’axiomes empêche la promotion. Un retour arrière rétablit le texte puis demande à Lake de remettre le cache en cohérence. En cas d’interruption brutale, comparer le fichier avec original.txt et candidat.txt avant toute restauration. Le rapport du dernier succès conserve l’état contrôlé, même si les sources ont changé depuis.

## Provenance et comparaison 134b

Le compteur end dénombre les occurrences dans les tables de modules. distinct dénombre les noms différents, multiple les noms présents dans plusieurs tables, external les noms dont la résolution est extérieure au corpus ou absente (absence bloquante). Voir origines.json et les champs owner, occurrences et variants de l’inventaire. Le champ module désigne la table du module retenu si elle est locale, sinon la première occurrence locale. Un nom rencontré dans une table locale n’est pas nécessairement une déclaration mathématique du projet. Les informations de documentation et de position sont résolues par nom.

Chaque paire module et nom doit être unique. Les effectifs bruts sont vérifiés avant regroupement. Le contrôle par nom porte sur la constante résolue dans l’environnement commun. Pour une occurrence de corps différent, les axiomes des références du type et du corps sont aussi recueillis dans cet environnement. Un type différent, une nature différente, une origine absente, un axiome propre ou une dépendance interdite bloquent la promotion. Ce contrôle ne rejoue pas chaque module dans son environnement isolé. La fermeture historique s’arrête aux variantes non résolues localement avec le même corps. La comparaison des anciens noms utilise les options d’affichage rétablies après l’inventaire. Les tests incluent un témoin Classical.choice et une simulation Python de double occurrence.

## Utilisation après 138

Les numéros 134 et 134b dans les messages et chemins désignent la version des outils. Le dernier rapport est indiqué par temp/dernier-controle.json. La commande etat contrôle les empreintes et le statut des paquets. Un écart limité aux documents est attendu juste après la rédaction du bilan. La sauvegarde du lot contient documents.json avec les empreintes postérieures au contrôle. Vérifier tout écart de sources ou de configuration avant de citer un résultat actuel.

Pour trouver une signature, employer par exemple `python3 Outils/theorie.py chercher Tiling.IsPerfect`. La recherche porte sur une sous-chaîne du nom, de l’espace ou du module. Pour les dépendances, `python3 Outils/theorie.py imports Graphes.IncidenceSpaces`. Les fichiers enregistrés dans le dossier du contrôle permettent aussi une analyse ciblée hors ligne. Les conversions 137 et 138 sont des vérifications supplémentaires propres à ces installations. La commande diff indique une variation de typeHash sans trancher sa portée mathématique. Conserver les scripts de livraison et les dossiers de comparaison utiles. Voir le [bilan](../Documentation/BILANS/BILAN-138.md).

## Architecture 161
- Architecture161.json : correspondance historique et exceptions de dépendances aux exemples déjà existantes.
- Migration161.py : contrôle comparatif conditionnant la promotion.
- Inspection.lean.in : empreintes de types et corps, brutes et normalisées pour les noms privés ; ordre historique des imports conservé par theorie.py.
- Après échec post-installation, reprendre via python3 Outils/Migration161.py ; ne pas promouvoir avec le contrôle ordinaire avant résolution.

161 validée : comparaison complète dans temp/controle134-y8vg115v/migration161.json ; référence renforcée temp/migration161-rxgplalv. Le contrôle ordinaire reprend après promotion, sans relancer la migration. Les rapports historiques restent intacts. Les empreintes normalisées sont des empreintes structurelles, pas une preuve cryptographique de l’identité des expressions.

## 183a — Verrou de publication actualisé
Sur approbation explicite, seule la constante d'empreinte du verrou
dans theorie.py est actualisée, à la suite de la divergence de
.gitignore exactement démontrée par l'empreinte d'archive. Aucune
modification des vérifications, tests, inspections ou critères de
promotion. Empreintes complètes et justification : [Bilan 183](../Documentation/BILANS/BILAN-183.md).
