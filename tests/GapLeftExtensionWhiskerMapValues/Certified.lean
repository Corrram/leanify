import GapLeftExtensionWhiskerMapValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftExtensionWhiskerMapValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftExtensionWhiskerMapValues "article.tex" using GapLeftExtensionWhiskerMapValues.Proofs
