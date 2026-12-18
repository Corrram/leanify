import GapUnblockJB303.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB303.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB303 "article.tex" using GapUnblockJB303.Proofs
