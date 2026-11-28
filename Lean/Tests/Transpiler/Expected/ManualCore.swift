enum ManualCore {
  static func choose(_ flag: Bool, _ count: Int) -> Int {
    if flag {
      return count + 1
    } else {
      return count
    }
  }
}
