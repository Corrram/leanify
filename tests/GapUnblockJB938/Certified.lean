import GapUnblockJB938.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB938.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB938 "article.tex" using GapUnblockJB938.Proofs
