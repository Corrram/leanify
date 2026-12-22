import GapFullAdjunctionCorrespondenceRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFullAdjunctionCorrespondenceRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFullAdjunctionCorrespondenceRecovery "article.tex" using GapFullAdjunctionCorrespondenceRecovery.Proofs
