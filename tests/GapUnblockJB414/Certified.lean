import GapUnblockJB414.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB414.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB414 "article.tex" using GapUnblockJB414.Proofs
