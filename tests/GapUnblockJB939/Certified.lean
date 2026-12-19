import GapUnblockJB939.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB939.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB939 "article.tex" using GapUnblockJB939.Proofs
