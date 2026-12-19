import GapUnblockJB641.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB641.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB641 "article.tex" using GapUnblockJB641.Proofs
