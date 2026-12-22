# Bilan 190 — Mission018 — IX.J.4

## 1. Objet et statut

Intégration officielle du théorème de transfert de courant de Burton–Pemantle, conformément aux 39 objectifs approuvés dans l’étude 188. P1, P2 et P3 acquis ; certification scientifique consolidée réussie le 19 décembre 2026 ; P3 et autorisation distincte de publication acquises le 19 décembre 2026.

Le [registre exhaustif de l’étude 190](../ETUDES/ETUDE-190-INTEGRATION.md) constitue la référence détaillée des correspondances nominatives, des objectifs, des adaptations et des réserves scientifiques.

## 2. Bilan scientifique

| Indicateur | Résultat |
|---|---:|
| Objectifs couverts | 39/39 |
| Modules expérimentaux | 37 |
| Déclarations expérimentales traitées | 182/182 |
| Modules officiels intégrés | 19 |
| Définitions intégrées | 12 |
| Théorèmes intégrés | 160 |
| Déclarations remplacées par réutilisation | 10 |
| Commentaires scientifiques corrigés | 3 |
| Modules scientifiques historiques modifiés | 0 |

Les six familles G à L sont couvertes. La preuve polynomiale multivariée du théorème principal est conservée. Les distinctions entre transfert potentiel, courant et symétrisé, les identités entières, les prescriptions mixtes, les conséquences structurelles et les six certificats scientifiques exacts sont intégrés.

Les dix remplacements comprennent six réutilisations Mathlib, trois mutualisations internes et une réutilisation historique directe. Les classifications P2 nominatives sont conservées ; la discordance des effectifs agrégés est rectifiée et documentée.

Les limites de portée H7, J5, J7 et K7 sont explicitées dans l’étude 190. Aucun élargissement du programme scientifique approuvé n’est revendiqué.

## 3. Bilan de certification et de conservation patrimoniale

| Indicateur | Lot 189 | Lot 190 | Variation |
|---|---:|---:|---:|
| Modules | 382 | 401 | +19 |
| Jobs de compilation | 3244 | 3786 | +542 |
| Déclarations auditées | 3866 | 4038 | +172 |
| Constantes distinctes | 5964 | 6209 | +245 |
| Imports redondants | 40 | 46 | +6 |
| Avertissements à examiner | 0 | 0 | 0 |
| Anomalies | 0 | 0 | 0 |
| Divergences | 0 | 0 | 0 |

Certification officielle 134b réussie en 94 secondes, code terminal 0. Aucun axiome non conforme. Configuration scientifique et outils officiels inchangés.

Rapport local : temp/controle134-8ryhof_a/rapport.json. SHA256 : 699ce51e30ba4f08cb7606dec3c86d6d894e22694613b9fce202ad06d92d5615. Les empreintes des quatorze pièces référencées ont été vérifiées.

Le différentiel officiel 189–190 signale exclusivement 245 additions de constantes. Les sources historiques et les 37 sources expérimentales sont préservées. Les six nouvelles redondances d’import sont identifiées et leur maintien explicite est motivé dans l’étude 190, sous réserve de P3.

Les particularités d’inspection et les limites probatoires sont conservées dans l’étude 190. La cause précise de l’apparition supplémentaire de ZMod.castHom.congr_simp dans les origines signalées n’est pas établie ; aucune anomalie ni divergence correspondante n’est constatée.

## 4. Bilan opérationnel de l’intégration

La préparation a exploité les méthodologies, les documents de reprise, l’étude 188, les résultats P1 et P2, les sources expérimentales et les résultats historiques pertinents. Le laboratoire n’a pas été modifié.

Les modules officiels ont été constitués progressivement et compilés par groupes de dépendances. Les contrôles intermédiaires ont permis de détecter et de corriger les insuffisances avant la certification consolidée.

| Intervention | Incident ou insuffisance | Résolution |
|---|---|---|
| 001 | Consultation Git inadaptée au laboratoire non versionné. | Abandon de cette hypothèse ; consultation directe des fichiers. |
| 024–025 | Compilation directe initiale ne produisant pas l’artefact Lake attendu. | Compilation Lake et adoption de cette méthode pour la suite. |
| 032–038 | Transmission initialement tronquée des listes d’axiomes. | Récupération des résultats complets dans le journal existant. |
| 045–049 | Échecs de constitution du module entier, notamment duplication de lignes par un filtre sed incorrect. | Correction du filtre et vérification des sept déclarations attendues. |
| 046 | Compilation demandée alors que le module attendu était absent. | Constitution correcte du module avant poursuite. |
| 050–052 | Échec d’élaboration du transport de l’adjugée ; deux occurrences temporaires de sorryAx. | Adaptation explicite entre mapMatrix et map ; recompilation conforme. |
| 055–057 | Effectif attendu incorrect pour les conséquences structurelles ; compilation suivante sur fichier absent. | Correction de l’effectif à seize et constitution du module. |
| 059–061 | Substitution textuelle trop large lors du remplacement de la restriction finie. | Substitutions délimitées et contrôle des identifiants. |
| 064–066 | Deux avertissements de simplification inutilisée. | Simplification de la preuve et recompilation sans avertissement. |
| 069–072 | Import insuffisant pour une déclaration nécessaire ; une occurrence temporaire de sorryAx. | Correction de l’import et recompilation conforme. |
| 073–074 | Recherche d’un résultat historique dans un module incorrect. | Localisation du résultat dans TransferRegression. |
| 088–089 | Comparaison initiale des noms relatifs et qualifiés insuffisamment normalisée. | Comparaison des identifiants terminaux après contrôle des collisions. |
| 090–094 | Première certification interrompue par une ambiguïté de namespace dans les directives d’audit. | Qualification de 154 directives ; conservation des 18 déjà qualifiées ; aucun changement des énoncés ni des preuves ; certification réussie. |

Les cinq échecs de constitution relevés aux interventions 045, 047, 048, 055 et 059 sont distingués des quatre échecs de compilation 046, 050, 056 et 069. Parmi ces derniers, deux sont des échecs d’élaboration. Les trois occurrences temporaires de sorryAx et les deux avertissements intermédiaires ont été éliminés avant certification. Ils ne constituent pas des défauts résiduels du lot certifié.

## 5. Bilan méthodologique et documentaire

La consolidation documentaire préserve les états historiques, notamment E7, et distingue le lot 190 certifié du dernier lot approuvé en P3.

Deux insuffisances documentaires ont été corrigées dans README.md : langue initialement inadaptée à la convention du document et modification erronée d’un effectif historique, rétabli à 382 modules.

Les consultations 112, 114 et 117 ont respectivement rencontré une option d’aide non reconnue, une sélection insuffisamment ciblée des objets de redondance et une recherche locale sans correspondance ni marqueur terminal. La comparaison officielle, la comparaison nominative des redondances et la constitution du registre P2 ont permis de poursuivre sans blocage.

Enseignements : vérifier les préconditions avant toute opération dépendante ; contrôler les effectifs réels avant installation ; préférer les substitutions délimitées ; exploiter les journaux existants avant recompilation ; qualifier les identifiants d’audit selon les exigences du contrôleur ; distinguer un code terminal réussi de la pertinence effective du résultat obtenu.

Les interventions locales sont exécutées par l’utilisateur. L’assistant fournit les commandes Bash et analyse leurs retours. Les consultations internes en lecture seule des documents transmis, notamment les extractions nominatives, ont été signalées au cours de la mission. Aucun nouvel outil Python de traitement local n’a été introduit ; les appels Python locaux concernent l’outil officiel existant.

La méthodologie n’est pas modifiée. Les enseignements ci-dessus constituent des observations opérationnelles, non des décisions méthodologiques nouvelles.

## 6. Réserves et suite de la mission

Aucune insuffisance scientifique bloquante résiduelle n’est identifiée dans le périmètre certifié. Les limites probatoires du manifeste expérimental, les particularités d’inspection et les décisions de conservation proportionnée sont explicitement maintenues.

La consolidation documentaire et la préparation des pièces officielles doivent être achevées avant soumission P3. Le présent bilan sera complété par les résultats des derniers contrôles documentaires.

Aucun commit ni aucune publication du lot 190 n’est engagé. P3 et l’autorisation distincte de publication demeurent des décisions humaines explicites. Le lot 189 reste la dernière référence approuvée.

## 7. Consolidation documentaire et préparation de P3

La consolidation documentaire I7 a actualisé les registres des définitions et théorèmes, les registres thématiques, les index modulaires et généraux, le programme scientifique, les index des études et bilans, l’état de référence, les décisions et la reprise opérationnelle. Elle a constitué l’étude 190 et le présent bilan, sans duplication du registre scientifique exhaustif.

Les états historiques et les acquis documentaires E7 sont préservés. REPRISE.md comporte 8859 caractères après actualisation, sous la limite impérative de 10000 caractères. Les contraintes permanentes sont conservées.

Les huit pièces officielles de certification ont été copiées intégralement depuis le dossier original et vérifiées par comparaison binaire. Six présentent une modification Git ; anomalies.json et ecarts.json sont identiques aux pièces antérieures. L’index d’audit est actualisé. Les sept autres pièces et journaux restent dans l’installation locale.

Le contrôle global 133 a réussi, code terminal 0, avec concordance exacte entre les listes de fichiers attendus et constatés.

| Contrôle | Résultat |
|---|---:|
| Fichiers suivis modifiés | 23 |
| Nouveaux fichiers | 21 |
| Total du périmètre Git | 44 |
| Nouveaux modules scientifiques | 19 |
| Directives d’audit qualifiées | 172 |
| Empreintes documentaires vérifiées | 15 |
| Pièces officielles identiques aux originaux | 8 |
| Objectifs documentés | 39 |
| Déclarations expérimentales documentées | 182 |

Les 44 fichiers comprennent 17 documents existants actualisés, six pièces d’audit modifiées, deux nouveaux documents permanents et 19 nouveaux modules scientifiques. Aucun fichier historique suivi hors de ce périmètre n’est modifié. Aucun changement n’est préparé dans l’index Git. Le contrôle git diff --check HEAD est réussi ; sa portée ne comprend pas les fichiers nouveaux non suivis.

Les contrôles documentaires ne constituent pas une nouvelle certification scientifique. L’empreinte documentaire du rapport officiel correspond à l’état antérieur à la consolidation finale. Aucune nouvelle compilation ni certification n’a été engagée pour ces seules actualisations documentaires.

Les consultations internes complémentaires du retour 126 ont été effectuées en lecture seule afin de vérifier les conventions de reprise. Aucun changement volontaire de mode ni modification de méthodologie n’a été effectué.

La préparation documentaire est achevée sous réserve du contrôle terminal de clôture. Le rapport P3 devra présenter les résultats acquis, les adaptations, les choix architecturaux et les réserves résiduelles. L’approbation humaine P3 et l’autorisation distincte de publication restent impérativement requises.

## 8. Régularisation stylistique et certification définitive

Le contrôle terminal 135 a détecté une unique espace terminale superflue, ligne 198 de Reseaux/TransferMinorConsequences.lean. L’utilisateur a explicitement approuvé sa suppression et l’actualisation de la certification officielle. Cette approbation ne constitue ni P3 ni une autorisation de publication.

La commande 136 a supprimé exactement un octet. La reconstitution inverse a confirmé l’identité de tout le reste du fichier, sans modification des énoncés, preuves ou directives d’audit.

| Empreinte du module | SHA256 |
|---|---|
| Avant correction | `00e686cb23b92218580dfd93c8ad9e6030318eee2daff1ea1bf7f21ac223b331` |
| Après correction | `7dbaaec997313a36406d1e2b206f5e86746e240b395e9413f990509f2bd52e4b` |

La certification officielle 137 a réussi en 59 secondes, code terminal 0, le 19 décembre 2026 à 20:19:58 UTC. Elle confirme intégralement les résultats scientifiques de 094. La comparaison officielle 138 ne signale aucun différentiel ; les sept pièces scientifiques autres que le rapport sont binaires identiques. Les agrégats technique et outils restent inchangés.

La certification définitive est conservée dans temp/controle134-jfqrhrzd. La certification initiale 094, temp/controle134-8ryhof_a, reste conservée comme preuve de l’état antérieur à la correction stylistique.

| Référence probatoire définitive | SHA256 |
|---|---|
| Rapport | `0886b951daf564003a692910524b37f9d03bd5726de9613cec95cad4eaa22d56` |
| Sources | `2605ac4c3f290933d0968481cad21157b221674bd444b531ca7bf289c0273876` |
| Documents lors de 137 | `e51aee866ac497b275391dab1278b76f378bf73b930e77c81fcded9c0f281d44` |

La commande 139 a vérifié les quatorze empreintes internes du rapport définitif et remplacé le seul rapport dans Documentation/Audit. Les sept autres pièces étaient déjà identiques. Les huit pièces officielles correspondent désormais à la certification 137.

La consultation 140 a examiné les 19 documents permanents. La commande 141 a actualisé quatre documents de référence, avec une erreur de transcription de l’empreinte initiale de l’index d’audit. Le contrôle 142 a confirmé les quatre empreintes actuelles, mais a reproduit cette erreur pour l’empreinte historique. Le contrôle 143 a reconstitué l’état antérieur par inversion des substitutions.

L’empreinte reconstituée db2daf508f671da6172c91cc64b3716b156b982da9b6bfb5526f5405e146a40a concorde exactement avec celle transmise lors de 132 et 140. Le différentiel reconstitué concorde également avec 132. Le marqueur prédéfini signalant une empreinte historique incomplète dans 143 était erroné : la transmission utilisateur était correcte, les transcriptions assistant étaient fautives. Aucune réserve probatoire ne subsiste sur ce point.

Ces incidents procéduraux n’affectent ni les résultats scientifiques ni les pièces officielles. L’usage de sha256sum --strict -c est retenu pour les contrôles restants de cette mission, sans modification permanente de la méthodologie.

La certification 137 constitue la référence probatoire courante du lot 190. P3 reste en attente de validation humaine explicite. Aucun commit ni aucune publication ne sont autorisés à ce stade.

## 9. Approbation P3 et consignation documentaire

Le 19 décembre 2026, après présentation du rapport officiel de soumission P3, l’utilisateur a explicitement répondu « J’approuve ». P1, P2 et P3 sont acquis pour Mission018, lot 190, IX.J.4.

L’approbation couvre les résultats scientifiques, les choix architecturaux, les dix remplacements par réutilisation, les six imports explicites redondants, la certification définitive 137, la consolidation documentaire, les réserves résiduelles et le bilan opérationnel et méthodologique.

Le contrôle terminal 145 a clos I7 avec 19 empreintes documentaires conformes, huit pièces officielles identiques, 21 nouveaux fichiers sans diagnostic stylistique et un périmètre Git de 44 fichiers. La consultation 146 et les actualisations 147 à 150 assurent la consignation documentaire de P3. Le contrôle terminal 151 doit en confirmer la concordance avant clôture I8.

Les mentions antérieures d’attente de P3 sont conservées comme témoignages des états historiques de la mission. La certification 137 demeure définitive ; aucune nouvelle certification scientifique ne résulte de ces seules actualisations documentaires.

Le lot 190 est la référence scientifique approuvée ; le lot 189 complété par E7 reste la dernière référence publiée. Aucun commit ni aucune publication 190 ne sont autorisés avant une décision humaine explicite distincte. IX.K et IX.L restent non engagées.

## 10. Autorisation et préparation de publication

Le contrôle 151 a confirmé la consignation complète de P3 : 19 empreintes documentaires conformes, huit pièces officielles identiques, 21 nouveaux fichiers sans diagnostic stylistique et périmètre Git exact de 44 fichiers. I8 est close.

Le 19 décembre 2026, l’utilisateur a explicitement répondu « J’autorise la publication ». La commande 152 a consigné cette décision distincte de P3, avec conservation intégrale des décisions antérieures.

Le contrôle 153 a confirmé la concordance initiale de HEAD, origin/main et main distant au commit E7 fddf3e39d3bca0abc8fc480643f7331a182e0d0b, ainsi que la destination GitHub autorisée. La consultation 154 et les actualisations documentaires 155 et 156 préparent la publication sans modification scientifique.

Les mentions antérieures d’attente d’autorisation sont historiques. Le périmètre autorisé reste limité à 44 fichiers : 19 nouveaux modules Lean, 19 documents permanents et six pièces officielles d’audit actualisées. Certification définitive 137 maintenue, sans nouvelle compilation ni nouvel audit.

La publication effective doit être constatée par le succès du push ordinaire et la concordance finale des références Git. IX.K et IX.L restent non engagées.

## Notice historique de provenance des pièces du lot 190

Notice conservée lors de la suppression des inventaires documentaires, le 22 décembre 2026. Elle décrit exclusivement le lot 190 et ne modifie pas la référence scientifique 192.


État scientifique local certifié 190, IX.J.4 — Mission018, certification du 19 décembre 2026 ; P3 acquise le 19 décembre 2026.

401 modules Lean, 4 038 déclarations explicitement auditées, 6 209 constantes distinctes ; 835 imports et 46 redondances structurelles. Compilation globale (3 786 jobs), tests témoins, audit historique et inspection consolidée réussis, sans avertissement à examiner, anomalie ni divergence. Axiomes usuels uniquement.

Les huit fichiers suivants sont des copies intégrales des pièces du contrôle consolidé original `temp/controle134-jfqrhrzd/`, vérifiées par empreintes et comparaison binaire. Les sept autres pièces et journaux restent dans l’installation locale.

- [rapport.json](../Audit/rapport.json) — synthèse du contrôle.
- [index.tsv](../Audit/index.tsv) — index des déclarations.
- [imports.json](../Audit/imports.json) — graphe des imports et dépendances.
- [inventaire.jsonl](../Audit/inventaire.jsonl) — inventaire détaillé des constantes.
- [couverture.json](../Audit/couverture.json) — couverture du contrôle.
- [origines.json](../Audit/origines.json) — origines multiples et variantes.
- [anomalies.json](../Audit/anomalies.json) — anomalies détectées.
- [ecarts.json](../Audit/ecarts.json) — écarts détectés.

Ces fichiers décrivent l’état scientifique certifié 190 ; ils ne constituent pas une nouvelle compilation ni un nouvel audit. Leur installation locale ne vaut ni approbation P3 ni autorisation de publication.

Les chemins locaux éventuellement présents sont ceux de l’environnement ayant produit le rapport original. Ils sont conservés sans modification des pièces conformément à la convention de publication 169.

La dernière référence publiée reste le lot 189, complété par E7. Ses pièces sont conservées dans l’historique Git au commit [fddf3e39](https://github.com/s-sergenton-boop/Theorie/tree/fddf3e39d3bca0abc8fc480643f7331a182e0d0b/Documentation/Audit). Les pièces publiques du lot 187 restent également accessibles au commit [100f262](https://github.com/s-sergenton-boop/Theorie/tree/100f262b32ea715d87c05996f9a03ae610bcb1e2/Documentation/Audit).

Certification 190 : contrôle officiel 134b du 19 décembre 2026 à 20:19:58 UTC, durée 59 secondes, code terminal 0.

Empreinte SHA-256 du rapport original : `0886b951daf564003a692910524b37f9d03bd5726de9613cec95cad4eaa22d56`.

Empreinte SHA-256 des sources certifiées : `2605ac4c3f290933d0968481cad21157b221674bd444b531ca7bf289c0273876`.

L’empreinte documentaire du rapport précède la consolidation documentaire finale. Les limites de couverture, les six nouvelles redondances d’import, les particularités d’inspection et la conservation patrimoniale sont consignées dans le [bilan 190](BILAN-190.md) et le [registre exhaustif 190](../ETUDES/ETUDE-190-INTEGRATION.md).

P3 acquise le 19 décembre 2026. Le lot 190 constitue la référence scientifique approuvée. Publication explicitement autorisée le 19 décembre 2026 ; concordance distante à vérifier après publication.
