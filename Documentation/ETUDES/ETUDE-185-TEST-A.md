# **TEST A — Rapport définitif d'expertise indépendante**

**Théorie IX.J.1 — Réseaux électriques pondérés**

**Périmètre :** missions expérimentales 006 à 011\
**Référentiel :** ETUDE-184-IX-J-1.md\
**État du dépôt principal :** lot 183\
**Commit :** `ad8d08e0060f511e329fa0174cddfeebbb86f70d`\
**Environnement :** Lean 4.33.1 — Mathlib v4.33.1\
**Date :** 19 décembre 2026\
**Protocole :** expertise scientifique, architecturale et formelle, exclusivement consultative.

## **I. Synthèse générale**

### **1. Verdict global**

Verdict indépendant du test A

# **Intégration envisageable après adaptations limitées**

Objectifs scientifiques complets

# **58/58**

Déclarations scientifiques examinées

# **216**

Contrôles axiomatiques réussis

# **230/230**

Empreintes préservées

# **23/23**

Erreurs mathématiques substantielles établies

# **0**

Dépendances à sorryAx détectées

# **0**

Les six missions constituent un ensemble scientifique cohérent couvrant les fondements algébriques des réseaux pondérés, les lois électriques, les problèmes aux limites, les principes variationnels, la résistance effective et les formes de transfert.

L'expertise n'a identifié aucune nécessité de correction mathématique substantielle.

Les adaptations recommandées concernent essentiellement l'organisation modulaire, la cohérence des conventions avec la théorie historique IX.I, le repositionnement de certains résultats généraux et l'élimination d'une redondance confirmée.

### **2. Validation finale de la préservation — A-014**

La comparaison avec les relevés initiaux d'A-001 confirme l'identité des 23 empreintes SHA-256 surveillées.

| Élément contrôlé                             | Identiques | Verdict      |
| -------------------------------------------- | ---------- | ------------ |
| Sources des missions 001 à 011               | 11/11      | Conforme     |
| Artefacts des missions 006 à 011             | 6/6        | Conforme     |
| Manifestes Lake                              | 2/2        | Conforme     |
| Fichiers initialement modifiés ou non suivis | 4/4        | Conforme     |
| **Total**                                    | **23/23**  | **Conforme** |

Le commit principal, l'état Git et les deux configurations `lean-toolchain` sont également inchangés.

Les trois fichiers modifiés et le fichier non suivi étaient déjà présents dans cet état avant le commencement du test.

**Aucune altération des éléments surveillés n'est constatée.** Cette conclusion porte sur le périmètre contrôlé et ne prétend pas constituer une certification exhaustive de l'intégralité des systèmes de fichiers.

### **3. Appréciation par dimension**

| Dimension                         | Appréciation         |
| --------------------------------- | -------------------- |
| Couverture scientifique           | Complète             |
| Cohérence mathématique            | Favorable            |
| Pertinence des hypothèses         | Favorable            |
| Généralité algébrique             | Favorable            |
| Compatibilité historique          | Établie              |
| Architecture d'intégration        | Adaptations limitées |
| Conformité axiomatique            | Favorable            |
| Concordance nominative            | Complète             |
| Reconstruction indépendante       | Non effectuée        |
| Préservation matérielle contrôlée | Conforme             |

## **II. Couverture détaillée des 58 objectifs**

La classification scientifique est indépendante de la classification architecturale des déclarations.

Dans les tableaux suivants, **Complet** signifie que l'objectif est couvert par les résultats existants, éventuellement par plusieurs déclarations complémentaires.

### **A — Fondements algébriques**

| Objectif | Résultat examiné                            | Verdict |
| -------- | ------------------------------------------- | ------- |
| A1       | Factorisation \\(L_c=BCB^{\mathsf T}\\)     | Complet |
| A2       | Expression des coefficients                 | Complet |
| A3       | Symétrie du laplacien                       | Complet |
| A4       | Sommes des lignes et colonnes nulles        | Complet |
| A5       | Annulation des potentiels constants         | Complet |
| A6       | Linéarité en conductances                   | Complet |
| A7       | Neutralité des boucles et réorientation     | Complet |
| A8       | Compatibilité avec les morphismes d'anneaux | Complet |
| A9       | Spécialisation aux conductances unitaires   | Complet |
| A10      | Factorisation du laplacien réduit           | Complet |

**Appréciation :** le choix d'un anneau commutatif pour les fondements algébriques est pertinent. Aucune hypothèse de positivité ou de connexité n'est artificiellement introduite à ce niveau.

Déclarations structurantes : `weightedLaplacian`, `weightedLaplacian_apply`, `weightedLaplacian_transpose`, `weightedLaplacian_map`, `weightedLaplacian_reorient`, `weightedReducedLaplacian_eq_gram`.

### **B — Lois électriques et énergie**

| Objectif | Résultat examiné                         | Verdict |
| -------- | ---------------------------------------- | ------- |
| B1       | Loi d'Ohm pondérée                       | Complet |
| B2       | Divergence du courant et laplacien       | Complet |
| B3       | Conservation globale des flux            | Complet |
| B4       | Loi des tensions sur un parcours fermé   | Complet |
| B5       | Identités de Green                       | Complet |
| B6       | Équivalence des expressions énergétiques | Complet |
| B7       | Semi-définie positivité                  | Complet |
| B8       | Caractérisation de l'énergie nulle       | Complet |
| B9       | Noyau et composantes connexes            | Complet |

**Appréciation :** la distinction entre courant électrique pondéré et différence de potentiel est correctement établie.

La formulation de la loi des tensions sur un parcours fermé apporte un résultat distinct de l'identité télescopique historique des cartes de rotation.

Déclarations structurantes : `weightedCurrent_ohm`, `incidence_weightedCurrent`, `sum_incidence_mulVec`, `sum_oriented_voltage_closed`, `weightedCurrent_green`, `weightedEnergy_eq_flowEnergy`, `weightedLaplacian_posSemidef`, `weightedLaplacian_mulVec_eq_zero_iff_reaches`.

### **C — Problème de Dirichlet pondéré**

| Objectif | Résultat examiné                                      | Verdict |
| -------- | ----------------------------------------------------- | ------- |
| C1       | Définie positivité du laplacien réduit                | Complet |
| C2       | Injectivité et inversibilité                          | Complet |
| C3       | Singularité en présence d'une composante inaccessible | Complet |
| C4       | Existence et unicité du problème aux limites          | Complet |
| C5       | Expression par inverse réduit                         | Complet |
| C6       | Existence pour une source équilibrée                  | Complet |
| C7       | Unicité à constante additive près                     | Complet |

**Appréciation :** la condition d'accessibilité de la frontière est correctement distinguée de la connexité globale.

Cette distinction permet de traiter des réseaux non connexes lorsque chacune de leurs composantes rencontre la frontière.

Déclarations structurantes : `weightedReducedLaplacian_posDef`, `weightedReducedLaplacian_isUnit_iff`, `weightedReducedLaplacian_det_eq_zero_of_not_reaches`, `existsUnique_weightedDirichlet`, `weightedDirichlet_interior_eq_inv`, `exists_weightedGroundedPotential`, `weightedLaplacian_mulVec_eq_iff_add_const`.

### **D — Principe de Dirichlet**

| Objectif | Résultat examiné                            | Verdict |
| -------- | ------------------------------------------- | ------- |
| D1       | Décomposition exacte de l'énergie           | Complet |
| D2       | Minimisation de l'énergie                   | Complet |
| D3       | Caractérisation de l'égalité et unicité     | Complet |
| D4       | Principe du maximum et du minimum           | Complet |
| D5       | Bornes des potentiels et courants unitaires | Complet |

**Appréciation :** les résultats distinguent convenablement l'identité algébrique, l'inégalité variationnelle et les conditions nécessaires à l'unicité.

Déclarations structurantes : `weightedEnergy_eq_add_of_harmonic`, `weightedEnergy_le_of_harmonic`, `weightedEnergy_eq_iff_current_eq_of_harmonic`, `eq_of_weightedEnergy_eq_of_harmonic`, `weightedDirichlet_interval_bounds`.

### **E — Principe de Thomson**

| Objectif | Résultat examiné                     | Verdict |
| -------- | ------------------------------------ | ------- |
| E1       | Annulation du terme croisé           | Complet |
| E2       | Décomposition de l'énergie des flots | Complet |
| E3       | Minimisation à divergence fixée      | Complet |
| E4       | Caractérisation de l'égalité         | Complet |
| E5       | Caractérisation par orthogonalité    | Complet |

**Appréciation :** la réserve initiale concernant E5 est levée par les résultats d'A-012.

L'existence du potentiel sous les hypothèses topologiques et électriques appropriées est couverte par Mission008. La caractérisation du courant par orthogonalité est couverte par Mission009.

Aucune nouvelle démonstration n'est nécessaire pour constater cette couverture scientifique.

Déclarations structurantes : `weightedCurrent_orthogonal_of_same_divergence`, `weightedFlowEnergy_eq_add_of_same_divergence`, `weightedFlowEnergy_le_of_same_divergence`, `weightedFlowEnergy_eq_iff_of_same_divergence`, `weightedCurrent_eq_iff_orthogonal_of_same_divergence`.

### **F — Conductance et résistance effectives**

| Objectif | Résultat examiné                           | Verdict |
| -------- | ------------------------------------------ | ------- |
| F1       | Existence et unicité du potentiel unitaire | Complet |
| F2       | Conductance effective comme flux           | Complet |
| F3       | Conductance effective comme énergie        | Complet |
| F4       | Caractérisation variationnelle             | Complet |
| F5       | Positivité et annulation                   | Complet |
| F6       | Symétrie                                   | Complet |
| F7       | Résistance effective réciproque            | Complet |
| F8       | Potentiel et flot de courant unitaire      | Complet |
| F9       | Caractérisation de Thomson                 | Complet |
| F10      | Lois d'homogénéité                         | Complet |
| F11      | Monotonie de Rayleigh                      | Complet |

**Appréciation :** les missions respectent la distinction essentielle entre l'accessibilité des pôles depuis les sommets et la connexité mutuelle des deux pôles.

La monotonie de Rayleigh est établie pour deux familles de conductances strictement positives sur un même réseau. L'extension à la suppression d'arêtes ou aux conductances nulles ne fait pas partie des exigences retenues.

### **G — Formes et coefficients de transfert**

| Objectif | Résultat examiné                            | Verdict |
| -------- | ------------------------------------------- | ------- |
| G1       | Potentiel mis à la masse par inverse réduit | Complet |
| G2       | Appariement de transfert                    | Complet |
| G3       | Bilinéarité et symétrie                     | Complet |
| G4       | Indépendance du sommet de référence         | Complet |
| G5       | Expression énergétique croisée              | Complet |
| G6       | Résistance effective et forme quadratique   | Complet |
| G7       | Compatibilité avec IX.I                     | Complet |

**Appréciation :** la séparation des coefficients de transfert de potentiel et de courant est scientifiquement importante et correctement prise en compte.

La différence de convention dans l'ordre des arguments de `weightedSourceTransfer` relève d'une adaptation architecturale et non d'une insuffisance scientifique.

### **H — Compatibilité, invariances et exemples**

| Objectif | Résultat examiné                          | Verdict |
| -------- | ----------------------------------------- | ------- |
| H1       | Spécialisation aux réseaux unitaires      | Complet |
| H2       | Invariance par réorientation              | Complet |
| H3       | Transport rationnel-réel                  | Complet |
| H4       | Cinq familles de certificats élémentaires | Complet |

**Appréciation :** les résultats de compatibilité permettent de rattacher la nouvelle théorie aux acquis historiques sans modifier la structure fondamentale `Network`.

Le transport rationnel-réel couvre les constructions algébriques et électriques prévues par l'étude, sans prétendre transporter intégralement toute la théorie variationnelle.

### **Bilan quantitatif des objectifs**

A — Fondements

10/10

B — Lois et énergie

9/9

C — Dirichlet

7/7

D — Principe de Dirichlet

5/5

E — Thomson

5/5

F — Résistance effective

11/11

G — Transferts

7/7

H — Compatibilité

4/4

**Couverture totale**

# **100 %**

| Classification scientifique             | Nombre |
| --------------------------------------- | ------ |
| Complet                                 | 58     |
| Complet avec adaptation justifiée       | 0      |
| Partiellement réalisé                   | 0      |
| Non réalisé                             | 0      |
| Indéterminé faute d'éléments suffisants | 0      |
| **Total**                               | **58** |

## **III. Inventaire critique des 216 déclarations**

### **1. Principes de classification**

Les catégories architecturales retenues sont les suivantes :

| Catégorie | Signification                                       |
| --------- | --------------------------------------------------- |
| A         | Déclaration directement intégrable                  |
| B         | Déclaration intégrable après adaptation             |
| C         | Déclaration redondante avec un acquis existant      |
| D         | Déclaration auxiliaire ou certificat de validation  |
| E         | Déclaration présentant une difficulté substantielle |

La catégorie D ne constitue pas une appréciation négative. Elle distingue les résultats auxiliaires et les certificats élémentaires des déclarations destinées à constituer l'interface scientifique principale.

Pour éviter toute ambiguïté, les groupes ci-dessous sont définis par leurs noms, leurs missions d'origine ou leurs préfixes. Chaque déclaration appartient à une seule catégorie.

### **2. Mission006 — Laplacien pondéré**

**6 déclarations : catégorie A intégralement.**

| Déclaration                              | Catégorie |
| ---------------------------------------- | --------- |
| `Network.weightedLaplacian`              | A         |
| `Network.weightedLaplacian_apply`        | A         |
| `Network.weightedLaplacian_transpose`    | A         |
| `Network.weightedLaplacian_row_sum`      | A         |
| `Network.weightedLaplacian_column_sum`   | A         |
| `Network.weightedLaplacian_mulVec_const` | A         |

Ces résultats constituent le socle algébrique de la théorie IX.J.1.

### **3. Mission007 — Propriétés algébriques et lois électriques**

**19 déclarations : catégorie A intégralement.**

| Groupe homogène                                                                                          | Nombre | Catégorie |
| -------------------------------------------------------------------------------------------------------- | ------ | --------- |
| `weightedLaplacian_add`, `smul`, `map`, `one`, `reorient`, `eq_of_eq_on_nonloops`                        | 6      | A         |
| `weightedReducedLaplacian`, `weightedReducedLaplacian_eq_gram`                                           | 2      | A         |
| `weightedCurrent`, `weightedCurrent_eq_mulVec`, `weightedCurrent_ohm`                                    | 3      | A         |
| `incidence_weightedCurrent`, `weightedCurrent_divergence_eq_iff`, `sum_incidence_mulVec`                 | 3      | A         |
| `sum_oriented_voltage_closed`, `sum_oriented_resistive_voltage_closed`                                   | 2      | A         |
| `weightedCurrent_green`, `weightedLaplacian_green`, `weightedCurrent_orthogonal_of_flow_divergence_zero` | 3      | A         |
| **Total**                                                                                                | **19** |           |

Les identités de Green et les lois de conservation possèdent une fonction propre dans la théorie pondérée. Leur proximité avec des résultats historiques ne justifie pas leur suppression.

### **4. Mission008 — Énergie et problème aux limites**

**26 déclarations : catégorie A intégralement.**

| Groupe homogène                                                                                                                                                    | Nombre | Catégorie |
| ------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ------ | --------- |
| `weightedEnergy`, `weightedFlowEnergy`                                                                                                                             | 2      | A         |
| `weightedLaplacian_quadratic_eq_energy`, `weightedEnergy_eq_flowEnergy`, `weightedEnergy_nonneg`, `weightedLaplacian_posSemidef`, `weightedEnergy_eq_zero_iff`     | 5      | A         |
| `weightedLaplacian_mulVec_eq_zero_iff_current`, `weightedLaplacian_mulVec_eq_zero_iff_reaches`                                                                     | 2      | A         |
| Propriétés du laplacien réduit : `mulVec`, `posDef`, `isUnit`, `injective`, `det_pos`, `det_ne_zero`, `inverse_spec`, `det_eq_zero_of_not_reaches`, `isUnit_iff`   | 9      | A         |
| `weightedDirichlet_unique`, `weightedDirichletPotential`, `weightedDirichletPotential_spec`, `existsUnique_weightedDirichlet`, `weightedDirichlet_interior_eq_inv` | 5      | A         |
| `sum_weightedLaplacian_mulVec`, `exists_weightedGroundedPotential`, `weightedLaplacian_mulVec_eq_iff_add_const`                                                    | 3      | A         |
| **Total**                                                                                                                                                          | **26** |           |

Le résultat caractérisant exactement l'inversibilité du laplacien réduit mérite une place structurante dans la future architecture.

### **5. Mission009 — Principes variationnels**

**17 déclarations : catégorie A intégralement.**

| Groupe homogène                                                                                                                               | Nombre | Catégorie |
| --------------------------------------------------------------------------------------------------------------------------------------------- | ------ | --------- |
| Décomposition de Dirichlet, minimisation et caractérisations de l'égalité                                                                     | 4      | A         |
| Troncature énergétique et principe du maximum                                                                                                 | 2      | A         |
| Bornes du potentiel unitaire, du gradient et du courant                                                                                       | 3      | A         |
| Orthogonalité, décomposition de Thomson, positivité et annulation de l'énergie des flots, minimisation, égalité et réciproque d'orthogonalité | 7      | A         |
| `weightedCurrent_loop`                                                                                                                        | 1      | A         |
| **Total**                                                                                                                                     | **17** |           |

La séparation entre les principes de Dirichlet et de Thomson est scientifiquement naturelle et doit être conservée dans la future organisation modulaire.

### **6. Mission010 — Résistance effective**

**37 déclarations : 35 en catégorie A et 2 en catégorie D.**

Les 35 déclarations directement intégrables comprennent les six définitions et les 29 théorèmes scientifiques relatifs aux potentiels unitaires, à la conductance, à la résistance effective, aux flots unitaires, aux caractérisations variationnelles, à l'homogénéité et à la monotonie.

Les deux exceptions sont :

| Déclaration                           | Catégorie | Justification                                   |
| ------------------------------------- | --------- | ----------------------------------------------- |
| `weightedLaplacian_mulVec_div`        | D         | Identité auxiliaire de manipulation matricielle |
| `weightedLaplacian_smul_mulVec_apply` | D         | Identité auxiliaire de changement d'échelle     |

Leur conservation est envisageable si elles facilitent les démonstrations ultérieures. Leur éventuelle généralisation ou substitution par une API Mathlib existante relève de l'intégration, et non du présent test.

Aucune redondance exacte n'a été établie pour ces deux résultats.

### **7. Mission011 — Transferts, compatibilité et certificats**

**111 déclarations examinées.**

#### **Catégorie B — Adaptations identifiées**

| Déclaration                           | Justification                                                                  |
| ------------------------------------- | ------------------------------------------------------------------------------ |
| `Network.weightedSourceTransfer`      | Harmonisation de l'ordre des arguments avec IX.I                               |
| `Network.weightedPairSource_reorient` | Propriété indépendante des conductances ; dénomination et emplacement à revoir |
| `weighted_zeroExtend_ratCast`         | Propriété générale de transport algébrique indépendante du réseau              |

La modification éventuelle de la convention de `weightedSourceTransfer` entraînera naturellement une vérification des déclarations qui en dépendent. Cela ne signifie pas que leurs énoncés mathématiques actuels présentent une erreur.

#### **Catégorie C — Redondance confirmée**

| Déclaration                   | Acquis historique    |
| ----------------------------- | -------------------- |
| `weighted_pairSource_reverse` | `pairSource_reverse` |

Le résultat historique est plus général, puisqu'il s'applique à un anneau arbitraire. Le résultat expérimental exprime la même propriété sur les réels sous la forme d'une multiplication scalaire par −1.

La redondance est mathématique, et non strictement syntaxique.

#### **Catégorie D — Certificats élémentaires**

Les 26 déclarations de l'espace de noms `Theorie.Reseaux.Elementary` sont regroupées comme suit :

| Groupe                   | Nombre | Catégorie |
| ------------------------ | ------ | --------- |
| `weightedSeries_*`       | 7      | D         |
| `weightedMixed_*`        | 8      | D         |
| `weightedDisconnected_*` | 4      | D         |
| `weightedSingular_*`     | 3      | D         |
| `weightedUnitSeries_*`   | 4      | D         |
| **Total**                | **26** |           |

Ces résultats doivent être conservés comme certificats scientifiques et tests de non-régression, de préférence dans des modules d'exemples distincts.

#### **Catégorie A — Autres déclarations de Mission011**

Les 81 déclarations restantes sont classées A. Elles couvrent les groupes fonctionnels suivants :

| Groupe fonctionnel                                              | Destination scientifique             |
| --------------------------------------------------------------- | ------------------------------------ |
| `weightedGroundedGeneralPotential*`                             | Potentiels mis à la masse            |
| `weightedGroundedTransferForm*`                                 | Formes bilinéaires                   |
| `weightedSourceTransfer*`, hors définition classée B            | Propriétés des appariements          |
| `weightedPotentialTransfer*`                                    | Transfert de potentiel               |
| `weightedCurrentTransfer*`                                      | Transfert de courant                 |
| `weightedReducedLaplacian*`                                     | Propriétés matricielles et transport |
| Compatibilités `*_one`                                          | Raccordement à la théorie historique |
| Invariances `*_reorient`, hors exception B                      | Réorientation                        |
| Transports `*_ratCast` et `*_exists_rat`                        | Compatibilité rationnelle-réelle     |
| Expressions de la résistance effective par inverse et transfert | Identification des constructions     |

Ce classement porte sur la pertinence scientifique des déclarations. Il ne garantit pas que leurs preuves pourront être déplacées sans ajustement d'importation ou de dépendance.

### **8. Bilan architectural consolidé**

## **Répartition des 216 déclarations**

A — Directement intégrables

184

B — Adaptations

3

C — Redondance

1

D — Auxiliaires et certificats

28

E — Difficultés

0

| Mission   | A       | B     | C     | D      | E     | Total   |
| --------- | ------- | ----- | ----- | ------ | ----- | ------- |
| 006       | 6       | 0     | 0     | 0      | 0     | 6       |
| 007       | 19      | 0     | 0     | 0      | 0     | 19      |
| 008       | 26      | 0     | 0     | 0      | 0     | 26      |
| 009       | 17      | 0     | 0     | 0      | 0     | 17      |
| 010       | 35      | 0     | 0     | 2      | 0     | 37      |
| 011       | 81      | 3     | 1     | 26     | 0     | 111     |
| **Total** | **184** | **3** | **1** | **28** | **0** | **216** |

La répartition des certificats élémentaires en catégorie D constitue un choix de classement architectural de cette expertise. Leur intégration dans des modules d'exemples demeure recommandée.

## **IV. Analyse critique des hypothèses mathématiques**

### **1. Positivité des conductances**

La théorie distingue correctement trois niveaux.

| Hypothèse                                          | Domaine d'application                                                            |
| -------------------------------------------------- | -------------------------------------------------------------------------------- |
| Conductances arbitraires dans un anneau commutatif | Fondements algébriques                                                           |
| Conductances réelles positives ou nulles           | Positivité énergétique et certaines inégalités                                   |
| Conductances réelles strictement positives         | Loi d'Ohm résistive, inversibilité, unicité et principes variationnels concernés |

Cette stratification évite d'imposer prématurément des hypothèses analytiques aux constructions algébriques.

Elle prépare également les développements ultérieurs nécessitant des coefficients symboliques.

### **2. Conductances nulles et énergie des flots**

La définition de l'énergie résistive utilise l'inverse des conductances :

\\[ \mathcal E_c(f)=\sum_e c_e^{-1}f_e^2. \\]

Dans Lean, l'inverse réel est totalisé :

\\[ 0^{-1}=0. \\]

Par conséquent, une arête de conductance nulle peut contribuer une énergie nulle même si le flot qui la traverse est non nul.

Ce comportement ne correspond pas à l'interprétation physique ordinaire d'une arête ouverte.

Cependant, les théorèmes essentiels de Thomson et les caractérisations d'annulation concernés utilisent la stricte positivité des conductances.

**Verdict : aucune erreur dans le domaine scientifique prévu, mais une restriction d'interprétation à documenter explicitement.**

### **3. Connexité et accessibilité de la frontière**

Trois conditions topologiques doivent demeurer distinctes.

| Condition                          | Fonction                                                            |
| ---------------------------------- | ------------------------------------------------------------------- |
| Chaque sommet atteint la frontière | Inversibilité du problème de Dirichlet                              |
| Chaque sommet atteint la masse     | Potentiel global mis à la masse                                     |
| Les deux pôles sont reliés         | Positivité de la conductance et résistance effective physique finie |

Les missions respectent cette distinction.

En particulier, l'accessibilité de la frontière ne nécessite pas que le réseau entier soit connexe.

### **4. Inverse matriciel totalisé**

Les constructions utilisant l'inverse matriciel sont définies algébriquement même lorsque la matrice est singulière.

Cette totalisation est compatible avec les conventions de Mathlib.

Il faut néanmoins distinguer la disponibilité formelle d'une expression de la validité de son interprétation comme solution électrique.

Les théorèmes de spécification, d'existence et d'unicité apportent les hypothèses nécessaires.

Aucune modification de la définition n'est imposée par cette observation.

### **5. Résistance effective et pôles déconnectés**

La conductance effective peut être nulle lorsque les pôles ne sont pas reliés.

La résistance physique correspondante n'est pas une résistance réelle finie égale à zéro.

Le corpus expérimental distingue correctement le comportement algébrique de l'inverse totalisé des résultats électriques nécessitant une conductance effective strictement positive.

Le certificat de non-existence d'un flot unitaire entre pôles déconnectés renforce cette distinction.

### **6. Sources arbitraires et sources équilibrées**

L'appariement de transfert peut être défini algébriquement pour des sources arbitraires.

En revanche, la réalisation d'une source comme divergence globale impose une conservation totale :

\\[ \sum_v s_v=0. \\]

L'indépendance de la masse nécessite également les hypothèses d'équilibrage prévues.

Les missions ne confondent pas la définition algébrique générale avec son interprétation électrique intrinsèque.

### **7. Différence de potentiel et courant physique**

La relation fondamentale est :

\\[ I_c(p)\_e=c_e\bigl(p\_{\mathrm{tail}(e)} -p\_{\mathrm{head}(e)}\bigr). \\]

La différence de potentiel et le courant ne coïncident que dans le cas unitaire ou dans certaines situations particulières.

Cette distinction est maintenue dans les lois électriques, les expressions énergétiques et les coefficients de transfert.

### **8. Transfert de potentiel et transfert de courant**

Pour une injection élémentaire associée à une arête \\(e\\), et une mesure sur une arête \\(f\\), on distingue :

\\[ Z(e,f)=b_f^{\mathsf T}L_c^{-1}b_e, \\]

et

\\[ Y\_{f,e}=c_f Z(e,f), \\]

où les vecteurs d'incidence sont restreints aux coordonnées hors masse.

La symétrie du transfert de potentiel ne signifie pas que le transfert de courant est symétrique.

La présence du facteur de conductance de l'arête cible est essentielle.

La séparation des deux constructions dans Mission011 constitue un point favorable important de l'expertise.

### **9. Principes variationnels et égalité**

Les missions distinguent les situations suivantes :

| Principe  | Minimisation               | Égalité                                                       |
| --------- | -------------------------- | ------------------------------------------------------------- |
| Dirichlet | Énergie à frontière fixée  | Égalité des gradients, puis des potentiels sous accessibilité |
| Thomson   | Énergie à divergence fixée | Égalité des flots sous stricte positivité                     |

La connexité globale n'est pas artificiellement imposée lorsque le potentiel ou la divergence réalisable est déjà donné.

### **10. Monotonie de Rayleigh**

Les résultats établissent la monotonie attendue :

\\[ c\leq c' \quad\Longrightarrow\quad C\_{\mathrm{eff}}(c)\leq C\_{\mathrm{eff}}(c'), \\]

et, dans le domaine admissible de la résistance effective,

\\[ R\_{\mathrm{eff}}(c')\leq R\_{\mathrm{eff}}(c). \\]

La portée démontrée concerne des conductances strictement positives sur un réseau fixé.

La monotonie stricte, les caractérisations détaillées des cas d'égalité et la suppression d'arêtes constituent des extensions possibles, mais ne sont pas des lacunes au regard des 58 objectifs retenus.

## **V. Expertise architecturale et compatibilité historique**

### **1. Conservation de la structure&#x20;**`Network`

Le choix de conserver la structure historique `Network` et de fournir les conductances comme données supplémentaires est satisfaisant.

Il préserve la représentation existante des sommets, des arêtes orientées, des boucles et des arêtes parallèles.

Il évite notamment de dupliquer la théorie topologique dans une nouvelle structure exclusivement électrique.

### **2. Espaces de noms**

Les espaces de noms `Theorie.Reseaux`, `Network` et `Elementary` sont globalement cohérents avec l'architecture historique.

Les principales exceptions concernent des résultats portant un préfixe `weighted` alors que leur énoncé ne dépend d'aucune pondération.

C'est le cas de `weightedPairSource_reorient` et de `weighted_zeroExtend_ratCast`.

### **3. Cohérence matricielle**

La construction par incidence et matrice diagonale est adaptée à la représentation des réseaux utilisée par le projet.

Elle permet de traiter uniformément les arêtes parallèles, les boucles et les changements d'orientation.

La factorisation matricielle constitue un point d'appui naturel pour les formes bilinéaires, les arguments énergétiques et les transports entre anneaux.

### **4. Réutilisation de Mathlib**

Les missions exploitent les outils matriciels et algébriques disponibles dans Mathlib, notamment les matrices diagonales, les produits matriciels, les notions de positivité et les inverses.

L'utilisation d'un laplacien de graphe simple comme remplacement direct de la construction expérimentale ne serait pas nécessairement adaptée à la représentation historique des réseaux indexés par leurs arêtes.

Aucune nécessité de remplacement global de l'architecture matricielle n'a été identifiée.

Cette appréciation ne constitue toutefois pas un inventaire exhaustif de toutes les possibilités de simplification offertes par Mathlib.

### **5. Réutilisation des acquis historiques**

Plusieurs raccordements sont particulièrement satisfaisants.

| Acquis historique                           | Contribution                 |
| ------------------------------------------- | ---------------------------- |
| `Network`                                   | Structure fondamentale       |
| Incidence et laplacien unitaire             | Socle matriciel              |
| Réorientation                               | Invariance des constructions |
| Laplacien réduit et extension par zéro      | Problèmes aux limites        |
| Identité `sum_current_mul_flow`             | Identité de Green pondérée   |
| Troncature des potentiels                   | Principe du maximum          |
| Flots unitaires                             | Résistance effective         |
| Sources élémentaires et formes de transfert | Compatibilité IX.I           |

La preuve de `weightedCurrent_green` réutilise directement l'identité historique d'adjonction. Cette démarche est conforme à une architecture cumulative.

### **6. Convention des arguments de transfert**

L'expertise A-013 a confirmé la différence suivante :

\\[ \begin{aligned} Z\_{\mathrm{historique}}(s,t) &=t_g^{\mathsf T}L_g^{-1}s_g,\\\ Z\_{\mathrm{expérimental}}(s,t) &=s_g^{\mathsf T}L\_{c,g}^{-1}t_g. \end{aligned} \\]

La symétrie de l'inverse rend les valeurs équivalentes dans le cadre correspondant.

Cependant, la convention historique identifie le premier argument à la source injectée et le second à la source de test.

**Recommandation : harmoniser l'interface publique pondérée avec cette convention historique.**

Il ne s'agit pas de modifier la signification mathématique des résultats, mais de réduire les ambiguïtés lors de leur utilisation ultérieure.

### **7. Transport rationnel-réel**

Le transport rationnel-réel est correctement isolé des résultats variationnels.

Les résultats relatifs à l'inverse réduit, aux potentiels et aux grandeurs électriques permettent d'exploiter les calculs rationnels exacts tout en conservant une théorie analytique sur les réels.

La propriété de transport de l'extension par zéro devrait être rattachée à un module général approprié.

### **8. Redondances**

Une redondance historique est confirmée : `weighted_pairSource_reverse`.

Les identités télescopiques et de Green ont, au contraire, été reconnues comme des résultats distincts ou des spécialisations scientifiquement utiles.

La recherche de redondances a été ciblée sur les dépendances pertinentes. Elle n'a pas consisté à relire l'intégralité des 311 modules historiques.

## **VI. Expertise des cinq certificats élémentaires**

### **1. Réseau série à conductances 2 et 3**

Conductance effective

# **6/5**

Résistance effective

# **5/6**

Le potentiel intermédiaire, les courants sous tension unitaire, la conductance effective, la résistance effective et le flot de courant unitaire sont couverts.

**Verdict : conforme.**

### **2. Arêtes parallèles opposées et boucle**

Conductance effective

# **5**

Résistance effective

# **1/5**

Ce certificat vérifie simultanément la prise en compte des arêtes parallèles, le signe des courants orientés et la neutralité électrique des boucles.

Les courants unitaires normalisés sont respectivement \\(2/5\\), \\(-3/5\\) et \\(0\\).

**Verdict : conforme.**

### **3. Pôles déconnectés**

**Conductance effective : 0**

Aucun flot unitaire admissible entre les pôles.

Le certificat traite correctement la déconnexion sans attribuer une résistance physique réelle finie nulle aux pôles déconnectés.

**Verdict : conforme.**

### **4. Composante inaccessible à la frontière**

**Laplacien réduit singulier**

\\(\det L\_{c,S}=0\\)

Ce certificat vérifie la nécessité de l'hypothèse d'accessibilité de la frontière.

Il complète utilement les résultats abstraits d'inversibilité.

**Verdict : conforme.**

### **5. Réseau série unitaire et compatibilité historique**

Les résultats `weightedUnitSeries_*` établissent le raccordement des constructions pondérées aux exemples historiques de conductance unitaire.

Pour deux résistances unitaires en série, les valeurs attendues sont :

| Grandeur                      | Valeur    |
| ----------------------------- | --------- |
| Potentiel intermédiaire       | \\(1/2\\) |
| Courant sous tension unitaire | \\(1/2\\) |
| Conductance effective         | \\(1/2\\) |
| Résistance effective          | \\(2\\)   |

**Verdict : conforme.**

### **Bilan des certificats**

Les cinq familles constituent une sélection pertinente de situations élémentaires.

Elles contrôlent non seulement les calculs numériques, mais aussi les conventions d'orientation, les hypothèses topologiques, la singularité et la compatibilité historique.

Les schémas ci-dessus sont des représentations explicatives des configurations étudiées, et non des objets supplémentaires produits ou vérifiés par Lean.

## **VII. Expertise formelle Lean 4**

### **1. Environnement effectif**

| Élément                       | Valeur contrôlée                           |
| ----------------------------- | ------------------------------------------ |
| Lean                          | 4.33.1                                     |
| Commit Lean                   | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Lake                          | 5.0.0-src+819816b                          |
| Révision Mathlib              | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Manifestes Lake               | Identiques                                 |
| Import terminal de Mission011 | Réussi                                     |

L'environnement effectif correspond à celui annoncé pour l'expérimentation.

### **2. Inventaire textuel**

| Mission   | Définitions | Théorèmes | Lignes    |
| --------- | ----------- | --------- | --------- |
| 006       | 1           | 5         | 82        |
| 007       | 2           | 17        | 268       |
| 008       | 3           | 23        | 550       |
| 009       | 0           | 17        | 337       |
| 010       | 6           | 31        | 532       |
| 011       | 5           | 106       | 1 391     |
| **Total** | **17**      | **199**   | **3 160** |

Les quantités annoncées sont confirmées.

### **3. Inventaire effectif des déclarations**

| Mission   | Explicites | Auxiliaires générés | Total interrogé |
| --------- | ---------- | ------------------- | --------------- |
| 006       | 6          | 1                   | 7               |
| 007       | 19         | 2                   | 21              |
| 008       | 26         | 0                   | 26              |
| 009       | 17         | 0                   | 17              |
| 010       | 37         | 3                   | 40              |
| 011       | 111        | 8                   | 119             |
| **Total** | **216**    | **14**              | **230**         |

La concordance nominative a été consolidée par A-013.

Les 14 déclarations supplémentaires sont des auxiliaires générés par Lean : équations de définitions, lemmes de congruence et auxiliaire de filtrage par motifs.

Elles ne doivent pas être confondues avec de nouveaux théorèmes scientifiques.

### **4. Axiomes transitifs**

Le contrôle A-011 a interrogé les dépendances axiomatiques des 230 déclarations sélectionnées.

Axiomes usuels

# **227**

Aucun axiome

# **3**

Déclarations dépendant de `sorryAx`

### **0**

Déclarations dépendant d'axiomes non usuels

### **0**

Les axiomes usuels rencontrés sont :

`propext`, `Classical.choice` et `Quot.sound`.

Aucune dépendance axiomatique inadmissible n'a été détectée parmi les déclarations interrogées.

### **5. Contrôles textuels**

La recherche effectuée lors d'A-008 n'a détecté aucune occurrence correspondant aux constructions interdites recherchées.

Cette vérification est complétée par la lecture des sources et le contrôle transitif des axiomes.

Aucun recours à `sorry`, `admit`, à un nouvel axiome ou à une désactivation injustifiée des contrôles n'a été identifié dans le corpus expérimental examiné.

### **6. Incidents techniques du test**

Deux incidents ont été rencontrés.

| Commande | Incident                                         | Résolution                                        |
| -------- | ------------------------------------------------ | ------------------------------------------------- |
| A-008    | Dépendances historiques absentes du chemin Lean  | A-009 : ajout du chemin des artefacts historiques |
| A-010    | Inférence incorrecte du type du compteur d'audit | A-011 : annotation explicite `Nat`                |

Ces deux incidents étaient imputables aux commandes proposées dans le cadre de l'expertise.

Ils ne constituent pas des erreurs des missions expérimentales.

Les deux commandes correctives ont abouti avec `LEAN_EXIT=0`.

### **7. Limites de la validation formelle**

L'expertise confirme l'importabilité des artefacts existants, la concordance nominative des déclarations et leurs dépendances axiomatiques transitives.

Elle ne constitue pas une reconstruction indépendante de toutes les preuves à partir des sources.

La distinction est importante : l'identité des empreintes sources et des artefacts entre le début et la fin du test garantit leur préservation, mais ne démontre pas à elle seule que les artefacts ont été produits à partir de ces sources exactes.

Aucune recompilation n'a été entreprise, conformément au protocole.

**Verdict formel : favorable dans le périmètre effectivement contrôlé.**

## **VIII. Proposition d'organisation pour une intégration ultérieure**

Cette proposition est exclusivement architecturale. Elle ne constitue ni une intégration, ni une modification de fichier, ni une demande de produire de nouvelles preuves.

### **1. Principe directeur**

La future organisation devrait suivre les dépendances mathématiques et les responsabilités scientifiques, plutôt que reproduire la succession chronologique des missions 006 à 011.

Organisation conceptuelle proposée. Ce schéma ne prétend pas représenter un graphe d'importations Lean déjà vérifié.

### **2. Répartition modulaire indicative**

| Module proposé                               | Contenu principal                          |
| -------------------------------------------- | ------------------------------------------ |
| `WeightedLaplacian.lean`                     | Fondements algébriques                     |
| `WeightedCurrent.lean`                       | Courants, lois d'Ohm et de Kirchhoff       |
| `WeightedEnergy.lean`                        | Énergies et identités énergétiques         |
| `WeightedReducedLaplacian.lean`              | Réduction, positivité et inversibilité     |
| `WeightedDirichlet.lean`                     | Existence, unicité et potentiels           |
| `WeightedDirichletPrinciple.lean`            | Minimisation et cas d'égalité              |
| `WeightedPotentialBounds.lean`               | Principe du maximum et bornes              |
| `WeightedThomsonPrinciple.lean`              | Minimisation des flots                     |
| `WeightedEffectiveResistance.lean`           | Conductance, résistance et flots unitaires |
| `WeightedEffectiveResistanceProperties.lean` | Symétrie, homogénéité et Rayleigh          |
| `WeightedTransferForms.lean`                 | Formes bilinéaires et sources générales    |
| `WeightedTransferCoefficients.lean`          | Transferts de potentiel et de courant      |
| `WeightedCompatibility.lean`                 | Spécialisation unitaire                    |
| `WeightedReorientation.lean`                 | Invariances électriques                    |
| `WeightedRational.lean`                      | Transport rationnel-réel                   |
| Modules `ElementaryWeighted*`                | Certificats et non-régression              |

Ces noms sont indicatifs. Leur adoption doit être appréciée au regard des conventions précises du dépôt et du graphe réel des dépendances.

### **3. Adaptations prioritaires**

| Priorité | Adaptation                                                   | Nature       |
| -------- | ------------------------------------------------------------ | ------------ |
| 1        | Harmoniser l'ordre des arguments de `weightedSourceTransfer` | Interface    |
| 2        | Réutiliser `pairSource_reverse`                              | Redondance   |
| 3        | Repositionner `weightedPairSource_reorient`                  | Architecture |
| 4        | Repositionner `weighted_zeroExtend_ratCast`                  | Architecture |
| 5        | Isoler les auxiliaires matriciels                            | Organisation |
| 6        | Séparer les certificats élémentaires                         | Validation   |

### **4. Documentation scientifique recommandée**

Une intégration ultérieure devrait expliciter les domaines d'interprétation physique des constructions totalisées, les hypothèses d'équilibrage des sources, les conventions des arguments de transfert et la distinction entre accessibilité de la frontière et connexité des pôles.

Ces précisions sont particulièrement utiles pour éviter des usages incorrects de définitions algébriquement disponibles en dehors de leur domaine électrique admissible.

Aucune modification de `METHODOLOGIE.md` n'est proposée.

## **IX. Bilan quantitatif et traçabilité**

### **1. Indicateurs scientifiques et architecturaux**

| Indicateur                                    | Résultat |
| --------------------------------------------- | -------- |
| Missions expertisées                          | 6        |
| Objectifs scientifiques                       | 58       |
| Objectifs complets                            | 58       |
| Lignes des missions                           | 3 160    |
| Définitions examinées                         | 17       |
| Théorèmes examinés                            | 199      |
| Déclarations scientifiques inventoriées       | 216      |
| Catégorie A                                   | 184      |
| Catégorie B                                   | 3        |
| Catégorie C                                   | 1        |
| Catégorie D                                   | 28       |
| Catégorie E                                   | 0        |
| Certificats élémentaires                      | 26       |
| Familles de certificats                       | 5        |
| Redondances historiques confirmées            | 1        |
| Erreurs mathématiques substantielles établies | 0        |

### **2. Indicateurs formels**

| Indicateur                                      | Résultat |
| ----------------------------------------------- | -------- |
| Déclarations explicites retrouvées dans Lean    | 216      |
| Auxiliaires générés identifiés                  | 14       |
| Interrogations `#print axioms` réussies         | 230      |
| Interrogations `#check` réussies                | 9        |
| Total des interrogations individuelles réussies | 239      |
| Entrées de l'inventaire nominatif effectif      | 230      |
| Dépendances à `sorryAx` détectées               | 0        |
| Axiomes non usuels détectés                     | 0        |
| Déclarations explicites manquantes              | 0        |
| Recompilations                                  | 0        |

Les 230 entrées de l'inventaire nominatif ne sont pas ajoutées aux 239 interrogations individuelles : elles constituent un contrôle distinct.

### **3. Documents et sources consultés**

| Ensemble                                         | Quantité                                    | Nature de la consultation                         |
| ------------------------------------------------ | ------------------------------------------- | ------------------------------------------------- |
| Missions 006 à 011                               | 6 fichiers                                  | Expertise des sources                             |
| Étude IX.J.1                                     | 1 document                                  | Référentiel scientifique intégral                 |
| Documents historiques et méthodologiques d'A-003 | 10 documents                                | Consultation documentaire, transmission intégrale |
| Modules historiques de fondement                 | 3 fichiers                                  | Lecture intégrale                                 |
| Modules historiques comparés lors d'A-013        | 4 fichiers                                  | Lecture ciblée des sections pertinentes           |
| Autres modules historiques                       | Non comptabilisés comme lectures intégrales | Références, dépendances et recherches ciblées     |
| Missions 001 à 005                               | 5 fichiers surveillés                       | Hors expertise scientifique autonome              |

Les documents d'A-003 comprennent `REPRISE.md`, `METHODOLOGIE.md`, `DEFINITIONS.md`, `THEOREMES.md`, `BIBLIOGRAPHIE.md`, les trois listings scientifiques, le programme IX.I–L et le bilan 183.

La transmission intégrale d'un document ne doit pas être assimilée automatiquement à une lecture exhaustive de chacune de ses lignes. Le décompte distingue donc les documents transmis, les consultations ciblées et les lectures intégrales établies.

Les références bibliographiques scientifiques ont été examinées à travers le référentiel documentaire du projet. Les ouvrages originaux de Doyle–Snell, Lyons–Peres et de Jong–Shokrieh n'ont pas fait l'objet d'une nouvelle expertise bibliographique indépendante.

### **4. Registre des commandes**

| Commande | Objet                                | Résultat                    |
| -------- | ------------------------------------ | --------------------------- |
| A-001    | État initial et empreintes           | Conforme                    |
| A-002    | Référentiel de l'étude               | Conforme                    |
| A-003    | Documentation scientifique           | Exploitée                   |
| A-004    | Fondements historiques et Mission007 | Exploitée                   |
| A-005    | Missions006 et 008                   | Exploitées                  |
| A-006    | Missions009 et 010                   | Exploitées                  |
| A-007    | Mission011                           | Exploitée                   |
| A-008    | Environnement et contrôles initiaux  | Import initial en échec     |
| A-009    | Résolution des dépendances           | Réussi                      |
| A-010    | Inventaire et axiomes                | Instrument initial en échec |
| A-011    | Contrôle axiomatique corrigé         | Réussi                      |
| A-012    | Vérifications ciblées                | Réussi                      |
| A-013    | Comparaison historique et nominative | Réussi                      |
| A-014    | Préservation finale                  | Conforme                    |

**14 commandes numérotées proposées, exécutées et reçues.**

Les commandes locales ont été exécutées exclusivement par l'utilisateur.

### **5. Synthèse des observations**

Les 19 observations enregistrées au cours de l'expertise se répartissent entre remarques de généralité scientifique, précautions d'interprétation, recommandations architecturales et incidents techniques d'audit.

Elles ne correspondent pas à 19 anomalies mathématiques.

Les principaux points à retenir sont :

| Sujet                              | Conclusion                         |
| ---------------------------------- | ---------------------------------- |
| Portée existentielle de E5         | Réserve levée                      |
| Identité télescopique              | Résultat distinct, à conserver     |
| Identité de Green                  | Réutilisation historique favorable |
| Inverse totalisé des conductances  | Précaution d'interprétation        |
| Inverse matriciel totalisé         | Précaution d'interprétation        |
| Hypothèses topologiques            | Distinctions satisfaisantes        |
| Rayleigh                           | Portée conforme au référentiel     |
| Auxiliaires matriciels             | À isoler selon les besoins         |
| Convention des transferts          | Adaptation limitée                 |
| Inversion des sources élémentaires | Redondance confirmée               |
| Réorientation des sources          | Repositionnement recommandé        |
| Transport de `zeroExtend`          | Repositionnement recommandé        |
| Incidents techniques               | Deux, résolus                      |

### **6. Préservation finale**

# **23/23 empreintes identiques**

Comparaison A-001 / A-014

Sources expérimentales et antérieures

11/11

Artefacts compilés surveillés

6/6

Manifestes Lake

2/2

Documents initialement modifiés ou non suivis

4/4

Commit principal

Identique

État Git

Identique

Configurations Lean

Identiques

Aucune modification des sources, aucune intégration, aucune nouvelle preuve et aucune recompilation des missions n'ont été demandées ou réalisées dans le cadre du protocole.

## **X. Conclusion indépendante définitive**

### **1. Conclusion scientifique**

Les missions 006 à 011 réalisent les 58 objectifs scientifiques du référentiel IX.J.1.

Les constructions algébriques, les lois électriques, les problèmes aux limites, les principes de Dirichlet et de Thomson, les résistances effectives et les formes de transfert constituent un ensemble cohérent.

Les hypothèses de positivité, d'accessibilité, de connexité et d'équilibrage sont globalement pertinentes et correctement distinguées.

Aucune erreur mathématique substantielle n'a été établie.

### **2. Conclusion architecturale**

L'expérimentation respecte la structure fondamentale de la théorie historique.

La conservation de `Network`, l'exploitation des constructions matricielles existantes, la réutilisation de résultats historiques et la spécialisation aux conductances unitaires constituent des éléments favorables.

Les adaptations identifiées sont limitées :

- harmonisation d'une convention d'interface ;
- repositionnement de deux résultats généraux ;
- élimination d'une redondance confirmée ;
- organisation des auxiliaires et des certificats dans des modules appropriés.

Aucune refonte de la théorie pondérée n'apparaît nécessaire.

### **3. Conclusion formelle**

Les artefacts compilés des six missions sont importables dans l'environnement Lean 4.33.1 contrôlé.

Les 216 déclarations scientifiques explicites ont été retrouvées dans l'environnement Lean.

Les 230 déclarations interrogées, auxiliaires générés compris, ne présentent aucune dépendance axiomatique inadmissible détectée.

Cette conclusion est favorable, sous la réserve explicite qu'aucune reconstruction indépendante des artefacts à partir des sources n'a été effectuée.

### **4. Conclusion méthodologique**

Le protocole consultatif a été respecté.

Les 23 empreintes surveillées sont identiques entre l'état initial et l'état final. Le commit principal et son état Git sont inchangés.

Les deux incidents techniques rencontrés ont été résolus et n'étaient pas imputables aux missions.

Les limites de l'expertise sont identifiées et ne sont pas dissimulées : recherche historique ciblée, absence de nouvelle consultation exhaustive des ouvrages scientifiques originaux, absence de reconstruction indépendante et périmètre matériel de préservation limité aux éléments surveillés.

### **5. Verdict final**

TEST A — DÉCISION FINALE

# **Favorable après adaptations limitées**

Intégration en l'état

Intégration après adaptations limitées

Corrections substantielles nécessaires

Éléments insuffisants pour conclure

**Couverture scientifique : 58/58**

**Conformité axiomatique contrôlée : 230/230**

**Préservation matérielle contrôlée : 23/23**

Au regard des résultats effectivement examinés, je considère que le corpus expérimental IX.J.1 issu des missions 006 à 011 possède une maturité scientifique suffisante pour envisager son intégration dans la théorie principale, après les adaptations architecturales limitées identifiées dans ce rapport et les validations propres à cette future intégration.

Ce verdict ne constitue pas une autorisation d'intégration automatique, ni une validation anticipée de travaux ultérieurs.

Il ne porte ni sur l'étude IX.J.2, ni sur les missions 001 à 005 considérées comme objets scientifiques autonomes, ni sur les autres développements futurs de la théorie.

**STATUT FINAL DU TEST A**

| Critère                  | Statut   |
| ------------------------ | -------- |
| Expertise scientifique   | Terminée |
| Expertise architecturale | Terminée |
| Contrôles formels prévus | Terminés |
| Contrôle de préservation | Terminé  |
| Rapport définitif        | Achevé   |
| Intégration effectuée    | Non      |
| Sources modifiées        | Non      |

**Le test A des missions 006 à 011 de la théorie IX.J.1 est clos.**