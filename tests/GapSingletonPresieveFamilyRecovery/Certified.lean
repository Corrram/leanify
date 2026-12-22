import GapSingletonPresieveFamilyRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSingletonPresieveFamilyRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSingletonPresieveFamilyRecovery "article.tex" using GapSingletonPresieveFamilyRecovery.Proofs
