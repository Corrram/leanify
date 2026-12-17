import GapUnblockJB146.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB146.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB146 "article.tex" using GapUnblockJB146.Proofs
