import GapUnblockJB231.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB231.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB231 "article.tex" using GapUnblockJB231.Proofs
