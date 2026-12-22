import GapUnblockJB510.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB510.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB510 "article.tex" using GapUnblockJB510.Proofs
